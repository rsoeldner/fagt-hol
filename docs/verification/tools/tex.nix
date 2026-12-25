let pkgs = import (builtins.getFlake "nixpkgs") {}; in
pkgs.texlive.combine { inherit (pkgs.texlive) scheme-medium tikz-cd stmaryrd mathtools enumitem fvextra upquote xurl tcolorbox environ pdfcol tikzfill; }

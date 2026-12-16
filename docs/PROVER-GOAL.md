Formalise the book "Fundamentals of Algebraic Graph Transformation" in HOL4, item by item, following the skill fagt-prove exactly.

Repeat: call fagt_next; formalise and prove the item it prints (statement exactly as the issue, proof along the outline, one-line comment per docs/STYLE.md); call fagt_submit; if it fails, fix and submit again, at most 3 times, then fagt_giveup with a one-line reason. When fagt_next exits with code 2 (nothing ready), the goal is complete for now.

Tasks: chapters 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, then appendices A, B, C. A chapter task is done when fagt_status shows no ready or in-progress issue of that chapter (label ch:NN). Never use any model other than this session's. Never edit docs/ENCODING.md or docs/STYLE.md.

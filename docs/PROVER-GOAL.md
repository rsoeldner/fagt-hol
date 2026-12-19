Formalise the book "Fundamentals of Algebraic Graph Transformation" in HOL4, one chapter at a time, following the skill fagt-prove exactly. Per item: call fagt_next; formalise and prove what it prints (statement exactly as the issue, proof along the outline, one-line comment per docs/STYLE.md); call fagt_submit; if it fails, fix and submit again, at most 3 times, then fagt_giveup with a one-line reason. Never use any model other than this session's. Never edit docs/ENCODING.md or docs/STYLE.md. Never add a hypothesis to make a proof go through. The ordered steps below are chapters; work them in order and do not skip one.

Step 1: Chapter 2. Done when fagt_status shows no ready or in-progress issue labelled ch:02 and fagt_next now returns an item of a later chapter or exit code 2.
Step 2: Chapter 3. Done when fagt_status shows no ready or in-progress issue labelled ch:03.
Step 3: Chapter 4. Done when fagt_status shows no ready or in-progress issue labelled ch:04.
Step 4: Chapter 5. Done when fagt_status shows no ready or in-progress issue labelled ch:05.
Step 5: Chapter 6. Done when fagt_status shows no ready or in-progress issue labelled ch:06.
Step 6: Chapter 7. Done when fagt_status shows no ready or in-progress issue labelled ch:07.
Step 7: Chapter 8. Done when fagt_status shows no ready or in-progress issue labelled ch:08.
Step 8: Chapter 9. Done when fagt_status shows no ready or in-progress issue labelled ch:09.
Step 9: Chapter 10. Done when fagt_status shows no ready or in-progress issue labelled ch:10.
Step 10: Chapter 11. Done when fagt_status shows no ready or in-progress issue labelled ch:11.
Step 11: Chapter 12. Done when fagt_status shows no ready or in-progress issue labelled ch:12.
Step 12: Chapter 13. Done when fagt_status shows no ready or in-progress issue labelled ch:13.
Step 13: Appendices A, B, C. Done when fagt_status shows no ready or in-progress issue of these appendices.

A step whose remaining issues are all needs-human or blocked-deps counts as done once each has a fagt_giveup line. When fagt_next exits with code 2 (nothing ready), stop: the goal is complete for now.

Prove with the holbuild MCP as `docs/skills/fagt-mcp` says (read `hol_file_status` first; background results count only after `hol_build` says proved).

Every turn ends with a tool call. Keep your reasoning short: decide the next step in a few lines, then call the tool. If a turn was cut off ("truncated") or had no tool call, do not think the problem through again: call `hol_file_status`, `hol_check` or `read` at once and work from its answer. A hard step you cannot split into a short next action after two such turns is a reason for `fagt_giveup` (or splitting it into `<item>_aux_<n>` lemmas), not for more thinking.

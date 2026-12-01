---
id: sec-annex-e-annex-c-diagnostics
title: Diagnostics
---

## Implementation-defined aspects of the accessibility diagnostics {#sec-annex-e-a11y-list}

- The message text of every `a11y_*` warning ([[ref:sec-a11y-diagnostics]]), including the way it names the element, attribute, role, value or handlers involved, the list of allowed values it quotes, and whether and which "did you mean" suggestion `a11y_unknown_aria_attribute` and `a11y_unknown_role` include (the reference uses a fuzzy string match against the ARIA attributes and ARIA roles).
- The source position (start and end offsets) reported for each warning: whether it is the element or the offending attribute. The reference reports the attribute for the per-attribute checks (except `a11y_interactive_supports_focus`, `a11y_no_interactive_element_to_noninteractive_role` and `a11y_no_noninteractive_element_to_interactive_role`, which it reports at the element), `a11y_invalid_attribute`, `a11y_role_supports_aria_props` and `a11y_role_supports_aria_props_implicit`, the `figcaption` element for `a11y_figcaption_index`, and the element otherwise.
- The order in which the warnings of one element, and of different elements, are emitted. Only the multiset of codes is normative.

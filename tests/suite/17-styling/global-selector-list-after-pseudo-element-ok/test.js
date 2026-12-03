import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: "Near misses of css_global_invalid_selector_list are accepted: after a pseudo-element, a :global(...) whose argument starts with a class, attribute or pseudo-class selector (not a type selector) is allowed",
	kind: 'compile',
	warnings: []
});

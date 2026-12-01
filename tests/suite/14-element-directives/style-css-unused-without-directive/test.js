import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.css"],
	description: "Without style attribute or style: directive, a [style] selector is unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});

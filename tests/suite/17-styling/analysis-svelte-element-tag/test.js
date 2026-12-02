import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.type","css.analysis.descendant"],
	description: "A svelte:element might match any type selector, as ancestor and as descendant (ported from the reference test css/dynamic-element-tag)",
	kind: 'compile',
	warnings: []
});

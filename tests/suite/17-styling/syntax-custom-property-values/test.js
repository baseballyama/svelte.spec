import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.custom-property-empty","css.global.root"],
	description: "Custom property declarations, including an empty value and !important alone (ported from the reference test css/css-vars)",
	kind: 'compile',
	warnings: []
});

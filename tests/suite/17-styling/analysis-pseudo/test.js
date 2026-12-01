import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.pseudo"],
	description: "Ordinary pseudo-classes and pseudo-elements do not prevent a match",
	kind: 'compile',
	warnings: []
});

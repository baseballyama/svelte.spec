import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.vendor","css.keyframes.unused-exempt"],
	description: "Keyframes at-rules with -webkit-, -moz- and -o- prefixes are accepted and not analyzed (ported from the reference test css/keyframes-autoprefixed)",
	kind: 'compile',
	warnings: []
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.unused-exempt"],
	description: "Keyframe selectors are not reported",
	kind: 'compile',
	warnings: []
});

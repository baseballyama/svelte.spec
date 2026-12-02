import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block","css.global.root"],
	description: ":root inside a :global block is not analyzed (ported from the reference test css/global-with-root)",
	kind: 'compile',
	warnings: []
});

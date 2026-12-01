import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.placement"],
	description: ":global(...) with arguments may appear inside :is(...)",
	kind: 'compile',
	warnings: []
});

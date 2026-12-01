import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.placement'],
	description: 'Comments, white space (including &nbsp;), const tags and declaration tags may surround an animated element (near miss of animation_invalid_placement)',
	kind: 'compile',
	warnings: []
});

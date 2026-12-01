import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption'],
	description: 'A video with src needs a captions track',
	kind: 'compile-warning',
	warnings: ['a11y_media_has_caption', 'a11y_media_has_caption']
});

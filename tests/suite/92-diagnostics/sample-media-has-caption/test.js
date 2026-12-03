import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption'],
	description: 'A video with src and without a captions track is reported (ported from validator/a11y-media-has-caption)',
	kind: 'compile-warning',
	warnings: ['a11y_media_has_caption', 'a11y_media_has_caption', 'a11y_media_has_caption']
});

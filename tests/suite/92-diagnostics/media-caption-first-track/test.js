import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption'],
	description: 'Only the first direct track child is considered, and kind is compared case-sensitively',
	kind: 'compile-warning',
	warnings: ['a11y_media_has_caption', 'a11y_media_has_caption', 'a11y_media_has_caption']
});

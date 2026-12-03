import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption', 'a11y.attr.dynamic'],
	description: 'A dynamic aria-hidden on a video does not suppress the warning (its static value is null, not "true"), and neither does a track whose kind has no value',
	kind: 'compile-warning',
	warnings: ['a11y_media_has_caption', 'a11y_media_has_caption']
});

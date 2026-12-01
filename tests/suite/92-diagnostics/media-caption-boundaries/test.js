import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption'],
	description: 'bind:muted is not a muted attribute, and a track with a dynamic kind does not provide captions',
	kind: 'compile-warning',
	warnings: ['a11y_media_has_caption', 'a11y_media_has_caption']
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.media-caption'],
	description: 'A captions track, muted, aria-hidden=true, no src or a spread suppress the warning',
	kind: 'compile',
	warnings: []
});

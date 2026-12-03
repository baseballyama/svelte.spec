import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.block-close-in-element', 'html.autoclose.direct-only'],
	description: 'A block close tag does not implicitly close an li that a start tag could close',
	kind: 'compile-error',
	error: { code: 'block_unexpected_close' }
});

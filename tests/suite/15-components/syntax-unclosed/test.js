import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.unclosed'],
	description: 'A component element without an end tag at the end of the source text is rejected with block_unclosed',
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});

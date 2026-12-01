import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.empty'],
	description: 'A clause fragment whose source text is a literal U+00A0 (white space for String.prototype.trim) emits block_empty',
	kind: 'compile-warning',
	warnings: ['block_empty']
});

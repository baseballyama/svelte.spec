import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag', 'if.else-duplicate'],
	description: 'A second else tag at the end of input is block_duplicate_clause: the rule for the order of the tags comes before the missing closing brace',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'block_duplicate_clause' }
});

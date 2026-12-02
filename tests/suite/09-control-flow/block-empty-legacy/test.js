import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.empty'],
	description: 'In legacy mode, block_empty is emitted for each clause fragment that consists only of white space',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['block_empty', 'block_empty', 'block_empty', 'block_empty', 'block_empty']
});

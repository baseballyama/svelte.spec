import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.empty'],
	description: 'A character reference that decodes to white space is not white space of the source text: no block_empty',
	kind: 'compile',
	warnings: []
});

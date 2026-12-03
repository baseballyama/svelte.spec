import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.runes-list'],
	description: 'In runes mode, white space (including a line feed) may follow the comma of the code list',
	kind: 'compile',
	warnings: []
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.text-placement'],
	description: 'Text in a table whose source is a character reference to U+0020 is checked by its value (white space only) and accepted',
	kind: 'compile',
	warnings: []
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.strings-and-urls'],
	description: 'The function name url is matched ASCII case-insensitively, as in CSS Syntax: semicolons and braces inside URL(...) do not end the value',
	kind: 'compile',
	warnings: []
});

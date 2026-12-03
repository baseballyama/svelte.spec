import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script-trailing'],
	description: 'A svelte-ignore comment after the semicolon that ends the previous node on the same line is a trailing comment of that node and does not suppress non_reactive_update for the next declaration',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	level: 'reference',
	warnings: ['non_reactive_update']
});

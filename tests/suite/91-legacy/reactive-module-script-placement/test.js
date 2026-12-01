import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A $: label in the module script is warned about and is an ordinary labeled statement',
	kind: 'compile-warning',
	compileOptions: { runes: false },
	warnings: ['reactive_declaration_invalid_placement']
});

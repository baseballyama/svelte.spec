import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A $: label that is not at the top level of the instance script is warned about',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_invalid_placement', 'reactive_declaration_invalid_placement']
});

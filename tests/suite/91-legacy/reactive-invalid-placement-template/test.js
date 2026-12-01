import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A $: labelled statement inside a template expression of a legacy component is warned about',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_invalid_placement']
});

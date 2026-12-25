import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A statement labelled $ in a function in a default value of the context pattern of an each block causes reactive_declaration_invalid_placement',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_invalid_placement']
});

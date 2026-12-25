import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A statement labelled $ in a function inside a reactive statement causes one reactive_declaration_invalid_placement',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_invalid_placement']
});

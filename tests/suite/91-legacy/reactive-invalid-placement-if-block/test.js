import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A statement labelled $ inside an if statement of the instance script is warned about',
	kind: 'compile-warning',
	warnings: ['reactive_declaration_invalid_placement']
});

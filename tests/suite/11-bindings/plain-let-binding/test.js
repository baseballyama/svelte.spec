import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'A binding to a non-state let variable is accepted (with the non_reactive_update warning when the variable is read in the template)',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: ['non_reactive_update']
});

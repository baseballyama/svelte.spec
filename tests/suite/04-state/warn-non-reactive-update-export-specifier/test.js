import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.variable.reassigned-export-specifier", "state.warn.non-reactive-update"],
	description: "An export specifier of the instance script of a runes component marks a plain variable as reassigned, so reading it in the template warns non_reactive_update",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['non_reactive_update']
});

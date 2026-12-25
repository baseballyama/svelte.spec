import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'state.warn.non-reactive-update'],
	description: 'The name of an action refers to the value of the await block that shadows a reassigned variable, so the variable is not referenced in the template',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'state.warn.non-reactive-update'],
	description: 'The name of an action refers to a const tag that is declared after the element in the same fragment and shadows a reassigned variable',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});

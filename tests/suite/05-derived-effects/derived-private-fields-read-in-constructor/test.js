import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field'],
	description: 'Private derived fields ($derived and $derived.by, one reading the other) read in the constructor have the values computed from the fields initialized before them (svelte sample deriveds-in-constructor)',
	kind: 'runtime',
	html: '<p>state,derived state,derived.by derived state</p>'
});

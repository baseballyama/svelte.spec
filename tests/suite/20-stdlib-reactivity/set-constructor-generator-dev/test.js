import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor', 'lib.reactivity.map.constructor'],
	description: 'In development mode, SvelteSet and SvelteMap constructed from a generator (an iterable that can be iterated only once) have all of its elements, in every mode (ported from runtime-runes/svelte-set-generators)',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>1;2; 2</p><p>a=1;b=2; 2</p>'
});

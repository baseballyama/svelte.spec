import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor', 'lib.reactivity.map.constructor'],
	description: 'In production mode, SvelteSet and SvelteMap constructed from a generator (an iterable that can be iterated only once) have all of its elements, in every mode (production counterpart of set-constructor-generator-dev)',
	kind: 'runtime',
	compileOptions: { dev: false },
	html: '<p>1;2; 2</p><p>a=1;b=2; 2</p>'
});

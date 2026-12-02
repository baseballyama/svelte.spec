import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.store-change', 'store.sub.legacy-reassigned-let'],
	description: 'In legacy mode, a store subscription evaluated after its binding is reassigned in the instance script, including by destructuring, reads the new store',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>0 42 42 2 31 32</p>'
});

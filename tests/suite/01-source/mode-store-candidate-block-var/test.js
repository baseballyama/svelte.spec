import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.store-candidate', 'store.sub.rune-name-declared'],
	description: 'A var declaration in a block of the instance script declares a store subscription candidate',
	kind: 'runtime',
	html: '<p>store</p>'
});

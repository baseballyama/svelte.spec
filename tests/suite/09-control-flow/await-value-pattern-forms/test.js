import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-pattern'],
	description: 'The value pattern supports computed, string and numeric keys, nested patterns, default values, holes and rest elements (svelte tests await-then-destruct-*)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>1:2:three</p><p>4:5:6:12</p><p>1:3,b-c,nested,rest1,rest2</p><p>1:3,4:dflt</p><p>…</p>',

	async test({ target, assert }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(target.querySelectorAll('p')[4].innerHTML, '1');
	}
});

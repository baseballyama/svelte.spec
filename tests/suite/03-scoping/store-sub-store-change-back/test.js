import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.update', 'store.sub.store-change'],
	description: 'A store name that is assigned another store and then its previous store, with no read in between, stays subscribed to that store',
	kind: 'runtime',
	html: '<button>swap</button><button>set</button><p>1</p>',

	test({ target, assert, flushSync }) {
		const [swap, set] = target.querySelectorAll('button');
		swap.click();
		flushSync();
		set.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '5');
	}
});

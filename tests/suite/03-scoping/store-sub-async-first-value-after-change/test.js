import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.async-first-value', 'store.sub.store-change'],
	description: 'After the store has been replaced by one that has not yet called its subscriber, the value is undefined and not that of the previous store',
	kind: 'runtime',
	html: '<button>change</button><p>1</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'undefined');
	}
});

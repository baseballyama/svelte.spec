import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.assign', 'store.sub.compound'],
	description: 'The store that an assignment sets is the one that the store name holds before the right-hand side is evaluated',
	kind: 'runtime',
	html: '<button>assign</button><button>compound</button><p>1</p>',

	test({ target, assert, logs, flushSync }) {
		const [assign, compound] = target.querySelectorAll('button');
		const sets = () => logs.splice(0).filter((l) => typeof l === 'number' || l.includes('set'));
		sets();
		assign.click();
		flushSync();
		assert.deepEqual(sets(), ['a: set 5', 5]);
		assert.equal(target.querySelector('p').textContent, '10');
		compound.click();
		flushSync();
		assert.deepEqual(sets(), ['a: set 7', 7]);
		assert.equal(target.querySelector('p').textContent, '10');
	}
});

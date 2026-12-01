import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.remove-transition'],
	description: 'An item that is outroing stays in the DOM when the remaining items of an each block that is the only child of its element are removed (reference bug: the element is emptied at once)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>remove a</button><button>clear</button><ul><li>a</li><li>b</li></ul>',

	test({ target, assert, flushSync, raf }) {
		const [removeA, clear] = target.querySelectorAll('button');
		const [ul] = target.querySelectorAll('ul');
		const a = ul.querySelector('li');

		removeA.click();
		flushSync();
		raf.tick(10);
		assert.equal(ul.querySelectorAll('li').length, 2);

		clear.click();
		flushSync();
		raf.tick(20);
		try {
			assert.equal(a.isConnected, true);
			assert.deepEqual([...ul.querySelectorAll('li')], [a]);
		} finally {
			// let the outro finish even when an assertion fails, so no animation loop task outlives the test
			raf.tick(200);
		}
		assert.equal(ul.querySelectorAll('li').length, 0);
	}
});

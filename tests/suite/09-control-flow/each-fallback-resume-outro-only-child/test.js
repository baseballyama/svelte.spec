import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback.resume-outro', 'each.fallback', 'each.render'],
	description: 'When the list becomes empty again while the else fragment is outroing, the else nodes are kept, also when the each block is the only child of its parent; a later non-empty list renders its items (reference defect: the only-child fast path empties the parent and loses the else fragment)',
	kind: 'runtime',
	html: '<button>add</button><button>clear</button><output><i>empty</i></output><span>0</span>',

	test({ target, assert, flushSync, raf }) {
		const [add, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const empty = output.querySelector('i');

		add.click();
		flushSync();
		raf.tick(30);
		assert.equal(empty.isConnected, true);

		clear.click();
		flushSync();
		raf.tick(300);
		assert.equal(output.querySelector('i'), empty);
		assert.htmlEqual(output.innerHTML, '<i>empty</i>');

		add.click();
		flushSync();
		raf.tick(600);
		assert.htmlEqual(output.innerHTML, '<p>a</p>');
		assert.htmlEqual(target.querySelector('span').innerHTML, '1');
	}
});

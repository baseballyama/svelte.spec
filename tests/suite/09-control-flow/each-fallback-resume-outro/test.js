import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback.resume-outro', 'each.fallback'],
	description: 'When the list becomes empty again while the else fragment is outroing, the outro is aborted and the same else nodes are kept; the block is followed by a sibling node',
	kind: 'runtime',
	html: '<button>add</button><button>clear</button><output><i>empty</i><b>sib</b></output>',

	test({ target, assert, flushSync, raf }) {
		const [add, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const empty = output.querySelector('i');

		add.click();
		flushSync();
		raf.tick(30);
		assert.equal(empty.isConnected, true);
		assert.equal(output.querySelectorAll('p').length, 1);

		clear.click();
		flushSync();
		raf.tick(300);
		assert.equal(output.querySelector('i'), empty);
		assert.equal(output.querySelectorAll('i').length, 1);
		assert.equal(output.querySelectorAll('p').length, 0);
		assert.equal(output.textContent, 'emptysib');

		add.click();
		flushSync();
		raf.tick(600);
		assert.htmlEqual(output.innerHTML, '<p>a</p><b>sib</b>');
	}
});

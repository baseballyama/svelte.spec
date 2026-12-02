import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.resume-outro', 'if.update.switch'],
	description: 'In an if block with else-if clauses, selecting the first branch again while its content is outroing keeps that content, and the content of the branch selected in between is removed after its outro',
	kind: 'runtime',
	html: '<button>one</button><button>zero</button><div><p>zero</p></div>',

	test({ target, assert, flushSync, raf }) {
		const [one, zero] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const first = div.querySelector('p');

		one.click();
		flushSync();
		raf.tick(30);
		assert.equal(first.isConnected, true);

		zero.click();
		flushSync();
		raf.tick(300);
		assert.equal(div.querySelectorAll('p').length, 1);
		assert.equal(div.querySelector('p'), first);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root.independent', 'reactivity.effect.root-independent'],
	description: 'An effect root created while the expression of a block is evaluated keeps running after the block runs again (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [rerun, count] = target.querySelectorAll('button');
		assert.deepEqual(logs, [0]);

		rerun.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');

		count.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
	}
});

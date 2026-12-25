import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.root-independent', 'reactivity.inv.no-lost-updates'],
	description: 'The effects of an effect root created in a block branch run when their dependencies change while the branch plays its outro, and after it (expected failure: the reference does not run them then nor after any later change)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, raf }) {
		const [hide, count] = target.querySelectorAll('button');
		assert.deepEqual(logs, [0]);

		hide.click();
		flushSync();
		count.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);

		raf.tick(200);
		assert.equal(target.querySelector('p'), null);
		count.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 2]);
	}
});

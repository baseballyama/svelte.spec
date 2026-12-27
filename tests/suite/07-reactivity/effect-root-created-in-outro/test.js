import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.root-independent', 'reactivity.inv.no-lost-updates'],
	description: "The effects of an effect root that an effect creates while its block plays an outro run, during the outro and after it (expected failure: the reference never runs them)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs, raf }) {
		const [hide, count] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.deepEqual(logs, [0]);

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

import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary-ends-flush', 'reactivity.inv.error-containment'],
	description: 'When an effect error escapes with no boundary, the flush ends and its batch is dropped: the remaining user effects of the batch do not run, not even at the next flushSync(); each runs again when it is next scheduled (here when one of its dependencies changes), and the failing effect keeps the dependencies of its failed run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [n, m] = target.querySelectorAll('button');
		logs.length = 0;
		n.click();
		assert.throws(() => flushSync(), /boom/);
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		flushSync();
		assert.deepEqual(logs, ['A 1']);
		m.click();
		flushSync();
		assert.deepEqual(logs, ['A 1', 'B 1 1']);
		n.click();
		flushSync();
		assert.deepEqual(logs, ['A 1', 'B 1 1', 'A 2', 'B 2 1']);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.deps.sync', 'effect.tracking'],
	description: 'A value read only by the teardown function of an effect is not a dependency of the effect: writing it does not re-run the effect, even after the teardown has run and read it. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [a, x] = target.querySelectorAll('button');
		flushSync(() => a.click());
		assert.deepEqual(logs, ['run 0', 'teardown x=0', 'run 1']);
		flushSync(() => x.click());
		flushSync(() => x.click());
		assert.deepEqual(logs, ['run 0', 'teardown x=0', 'run 1']);
		flushSync(() => a.click());
		assert.deepEqual(logs, ['run 0', 'teardown x=0', 'run 1', 'teardown x=2', 'run 2']);
	}
});

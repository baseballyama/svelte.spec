import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.effect.teardown-own-writes'],
	description: 'A write made by the teardown of an effect to one of its dependencies, before the re-run starts, is seen by the re-run and does not make the effect run again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const a = target.querySelector('button');
		a.click();
		flushSync();
		a.click();
		flushSync();
		assert.deepEqual(logs, ['run 0 0', 'run 1 0', 'run 2 10']);
	}
});

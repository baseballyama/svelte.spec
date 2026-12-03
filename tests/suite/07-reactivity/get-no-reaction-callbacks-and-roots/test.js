import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.no-reaction', 'untrack.inv.untracked'],
	description: 'Reads made in a timer or promise callback started by an effect, and in the function of an $effect.root, record no dependency: writing the source re-runs nothing',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs }) {
		await new Promise((r) => setTimeout(r, 5));
		assert.deepEqual(logs.splice(0), ['root 0', 'effect', 'then 0', 'timeout 0']);
		target.querySelector('button').click();
		flushSync();
		await new Promise((r) => setTimeout(r, 5));
		assert.deepEqual(logs, []);
	}
});

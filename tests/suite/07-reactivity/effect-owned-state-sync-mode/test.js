import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.effect-sync'],
	description: 'Without experimental async, state created while an effect runs is not a dependency of that effect, so writing it does not re-run the effect (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['run 0']);
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'run 1']);
	}
});

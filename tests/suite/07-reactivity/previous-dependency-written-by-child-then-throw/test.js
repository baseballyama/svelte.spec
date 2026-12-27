import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.no-dependencies', 'reactivity.inv.no-spurious-reruns'],
	description: "An effect whose run reads nothing and throws does not run again because a child effect wrote what its previous run read, also when an error boundary handles the exception and the flush goes on",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, ['run']);

		button.click();
		flushSync();
		assert.deepEqual(logs, ['run', 'run']);

		button.click();
		flushSync();
		assert.deepEqual(logs, ['run', 'run']);
	}
});

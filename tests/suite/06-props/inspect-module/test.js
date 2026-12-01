import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.init', 'inspect.with.update', 'inspect.destroy'],
	description: '$inspect works in a Svelte module inside $effect.root, and stops when the root is destroyed',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },

	test({ module, assert, logs }) {
		const counter = new module.Counter();
		const stop = module.watch(counter);
		counter.value = 1;
		stop();
		counter.value = 2;
		assert.deepEqual(logs, [
			['init', 0],
			['update', 1]
		]);
	}
});

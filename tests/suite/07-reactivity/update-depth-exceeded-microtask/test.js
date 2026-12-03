import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded'],
	description: 'When a microtask flush does not settle, effect_update_depth_exceeded is thrown from the microtask (an uncaught exception)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_update_depth_exceeded',
	async test({ target }) {
		target.querySelector('button').click();
		await new Promise((r) => setTimeout(r, 10));
	}
});

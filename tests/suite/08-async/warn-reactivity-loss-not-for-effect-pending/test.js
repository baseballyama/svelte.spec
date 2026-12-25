import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'await_reactivity_loss is not emitted when $effect.pending() is updated while an async function that reads no state is running',
	kind: 'runtime',
	level: 'diagnostic',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		target.querySelector('button').click();
		await tick();
		await tick();
		assert.equal(target.querySelector('p').textContent, 'b');
	}
});

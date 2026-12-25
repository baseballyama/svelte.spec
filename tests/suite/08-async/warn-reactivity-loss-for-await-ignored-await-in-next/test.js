import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await-ignore', 'async.warn.reactivity-loss'],
	description: 'A svelte-ignore comment on a for await statement does not cover an await in the next method of the iterator: state read after it causes await_reactivity_loss (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ target, assert, tick }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');
	}
});

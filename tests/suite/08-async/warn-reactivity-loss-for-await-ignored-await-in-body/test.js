import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-ignore', 'async.warn.reactivity-loss-for-await'],
	description: 'A svelte-ignore comment on an await in the body of a for await statement does not cover the awaits of the statement: state read by the next call of next causes await_reactivity_loss (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ target, assert, tick }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');
	}
});

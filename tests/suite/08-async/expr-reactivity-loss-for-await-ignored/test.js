import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await-ignore'],
	description: 'A svelte-ignore await_reactivity_loss comment on a for await statement suppresses the warning for reads made by its iterator (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3');
	}
});

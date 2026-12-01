import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'await_reactivity_loss is not emitted when state is passed in as arguments or read with untrack after the await (client only: runtime warnings are a client feature)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>11 11</p>');
	}
});

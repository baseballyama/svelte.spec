import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'An update made in a microtask while an async expression of an earlier update is pending does not cause await_reactivity_loss, and both updates are shown (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		const [increment] = target.querySelectorAll('button');
		increment.click();
		await new Promise((r) => setTimeout(r, 10));
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>1 1</p>');
	}
});

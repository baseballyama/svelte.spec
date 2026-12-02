import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'No await_reactivity_loss warning is emitted for a read after an await of a called function when the state is already a direct dependency of the async expression (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		button.click();
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1</p><button>count++</button>');
	}
});

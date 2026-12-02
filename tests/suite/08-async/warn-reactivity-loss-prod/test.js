import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss', 'async.expr.function-not-restored'],
	description: 'Outside development mode, a read after an await of a called async function emits no await_reactivity_loss warning, and the state is still not a dependency (client only: the server does not re-evaluate expressions)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: false },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>b</button><p>11</p>');

		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>b</button><p>11</p>');
	}
});

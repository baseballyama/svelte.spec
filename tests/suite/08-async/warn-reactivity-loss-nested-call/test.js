import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'A read after an await in a function called (indirectly) by an async expression causes await_reactivity_loss once per run, even when another async function called before it is still suspended (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss', 'await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await new Promise((r) => setTimeout(r, 25));
		const [count] = target.querySelectorAll('button');
		count.click();
		await new Promise((r) => setTimeout(r, 25));
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>0</button><p>1</p>');
	}
});

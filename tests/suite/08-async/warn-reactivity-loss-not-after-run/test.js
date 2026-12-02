import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'State read by unrelated code (a synchronous update of another expression) while an async function of a pending run is suspended does not cause await_reactivity_loss (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		const [x, y] = target.querySelectorAll('button');
		y.click();
		await tick();
		x.click();
		await new Promise((r) => setTimeout(r, 20));
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1 1</p><button>x++</button><button>y++</button>');
	}
});

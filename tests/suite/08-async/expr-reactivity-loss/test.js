import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.function-not-restored', 'async.warn.reactivity-loss'],
	description: 'State read after an await inside a called async function is not a dependency; in development mode await_reactivity_loss is emitted (client only: the server does not re-evaluate expressions)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await tick();
		const [b] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');

		b.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');
	}
});

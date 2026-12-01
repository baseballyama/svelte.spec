import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await'],
	description: 'Near miss: state read by the first call of next of a for await loop, before any await of the function, is a dependency of the async expression and does not emit await_reactivity_loss (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');

		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '12');
	}
});

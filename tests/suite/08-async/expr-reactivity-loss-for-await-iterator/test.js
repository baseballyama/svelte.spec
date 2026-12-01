import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss-for-await'],
	description: 'State read by the next method of an async iterator in the second step of a for await loop is read after an await of the loop, so await_reactivity_loss is emitted and the state is not a dependency (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');

		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');
	}
});

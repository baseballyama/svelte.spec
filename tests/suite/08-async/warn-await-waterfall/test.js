import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.waterfall'],
	description: 'In development mode, an async derived that resolves but is not read while a later async derived of the same script is still being created emits await_waterfall (client only: development warnings of the client runtime; proposed expected failure: the reference does not emit it outside forks, because it compares the new value after storing it)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_waterfall'],

	async test({ assert, target }) {
		await new Promise((f) => setTimeout(f, 100));
		assert.htmlEqual(target.innerHTML, '<p>1 2</p>');
	}
});

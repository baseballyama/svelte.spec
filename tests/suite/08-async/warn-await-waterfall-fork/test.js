import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.waterfall'],
	description: 'In development mode, an async derived that obtains a new value in a fork, where nothing reads it before a timer task runs, emits await_waterfall (client only: development warnings of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_waterfall'],

	async test({ assert, target, warnings }) {
		await new Promise((f) => setTimeout(f, 20));
		assert.deepEqual(warnings, []);
		assert.htmlEqual(target.innerHTML, '<button>fork</button><p>2</p>');

		target.querySelector('button').click();
		await new Promise((f) => setTimeout(f, 20));
		assert.deepEqual(warnings, ['await_waterfall']);
		assert.htmlEqual(target.innerHTML, '<button>fork</button><p>2</p>');
	}
});

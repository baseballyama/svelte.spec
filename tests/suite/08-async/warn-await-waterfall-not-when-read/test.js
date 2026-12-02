import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.waterfall'],
	description: 'No await_waterfall warning is emitted for an async derived that the template reads as soon as it resolves, initially and after an update (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: [],

	async test({ assert, target, tick }) {
		await new Promise((f) => setTimeout(f, 50));
		assert.htmlEqual(target.innerHTML, '<button>more</button><p>10</p>');

		target.querySelector('button').click();
		await tick();
		await new Promise((f) => setTimeout(f, 10));
		assert.htmlEqual(target.innerHTML, '<button>more</button><p>20</p>');
	}
});

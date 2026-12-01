import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'When an async derived re-evaluates and its promise rejects, the error is handled by the nearest error boundary',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>fail</button><p>ok</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [fail] = target.querySelectorAll('button');

		fail.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>fail</button><p>failed: derived</p>');
	}
});

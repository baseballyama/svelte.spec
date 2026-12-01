import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'When the promise of an await expression rejects, the rejection reason is handled by the nearest error boundary',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>fail</button><p>ok</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [fail] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>fail</button><p>ok</p>');

		fail.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>fail</button><p>failed: oops</p>');
	}
});

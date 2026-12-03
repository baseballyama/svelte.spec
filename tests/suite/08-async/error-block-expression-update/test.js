import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'When the async expression of a block rejects on an update, the rejection is passed to the nearest error boundary, which shows its failed snippet',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><p>ok</p><span>0</span>',

	async test({ assert, target, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>ok</p><span>0</span>');

		button.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>failed 1</p>');
	}
});

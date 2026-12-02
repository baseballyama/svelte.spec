import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary', 'async.derived.rerun'],
	description: 'When a rerun of an async derived rejects, the boundary shows its failed snippet; calling reset recreates the content, which evaluates the derived afresh',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: 'pending',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>ok</button>');

		let [button] = target.querySelectorAll('button');
		button.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>reset</button>');

		[button] = target.querySelectorAll('button');
		button.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>ok</button>');
	}
});

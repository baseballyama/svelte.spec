import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.nearest'],
	description: 'Async work is attributed to the nearest boundary with a pending snippet: an inner pending boundary does not hold up the outer content',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>outer</button><button>inner</button><p>loading outer</p>',

	async test({ assert, target, tick }) {
		const [outer, inner] = target.querySelectorAll('button');

		outer.click();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>outer</button><button>inner</button><h1>outer</h1><p>loading inner</p>'
		);

		inner.click();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>outer</button><button>inner</button><h1>outer</h1><h2>inner</h2>'
		);
	}
});

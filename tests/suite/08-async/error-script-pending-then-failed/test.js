import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary', 'async.pending.initial'],
	description: 'When a top-level await of a child script rejects while its boundary shows the pending snippet, the boundary replaces the pending snippet with its failed snippet',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>reject</button><p>pending</p>',

	async test({ assert, target, tick }) {
		const [reject] = target.querySelectorAll('button');
		reject.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>reject</button><p>failed</p>');
	}
});

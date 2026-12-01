import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.effects-deferred'],
	description: 'Effects created inside a boundary that shows its pending snippet run only when the content is revealed; effects outside run as usual',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>resolve</button><p>loading</p>',

	async test({ assert, target, tick, logs }) {
		const [resolve] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['outside']);

		resolve.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>resolve</button><p>done</p>');
		assert.deepEqual(logs, ['outside', 'inside']);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.merged', 'async.batch.supersede'],
	description: 'When a later batch supersedes an earlier one and settles first, the settled() promises of both batches resolve when the later one is committed, and the obsolete run is ignored when it settles',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [increment, pop] = target.querySelectorAll('button');
		increment.click();
		await tick();
		increment.click();
		await tick();
		pop.click();
		await tick();
		assert.deepEqual(logs, ['settled 2', 'settled 2']);
		assert.htmlEqual(target.innerHTML, '<p>2</p><button>increment</button><button>pop</button>');

		pop.click();
		await tick();
		assert.deepEqual(logs, ['settled 2', 'settled 2']);
		assert.htmlEqual(target.innerHTML, '<p>2</p><button>increment</button><button>pop</button>');
	}
});

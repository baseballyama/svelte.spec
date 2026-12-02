import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.supersede', 'async.error.boundary'],
	description: 'When the run of the latest of several overlapping updates rejects first, the boundary shows its failed snippet, and the earlier, now obsolete runs change nothing when they settle',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const [increment, pop] = target.querySelectorAll('button');
		increment.click();
		await tick();
		increment.click();
		await tick();
		increment.click();
		await tick();

		pop.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><button>pop</button> failed');

		pop.click();
		await tick();
		pop.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><button>pop</button> failed');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.supersede'],
	description: 'When a later update resolves first it is committed, and the earlier, now obsolete, result is discarded when it arrives',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><button>pop</button><p>0: 0</p>',

	async test({ assert, target, tick, flushSync }) {
		await tick();
		const [increment, shift, pop] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		increment.click();
		flushSync();
		increment.click();
		flushSync();

		pop.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2: 2');

		shift.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2: 2');
	}
});

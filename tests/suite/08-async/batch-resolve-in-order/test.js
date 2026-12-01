import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.overlap'],
	description: 'Overlapping updates that resolve in order are each committed in turn',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><button>pop</button><p>0: 0</p>',

	async test({ assert, target, tick, flushSync }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		increment.click();
		flushSync();
		increment.click();
		flushSync();
		await tick();
		assert.htmlEqual(p.innerHTML, '0: 0');

		shift.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '1: 1');

		shift.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2: 2');
	}
});

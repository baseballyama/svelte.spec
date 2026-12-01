import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.commit'],
	description: 'A change whose async work is pending is not reflected anywhere in the DOM, including synchronous expressions that depend on it, until the work resolves',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>a</button><button>shift</button><p>1 + 2 = 3</p>',

	async test({ assert, target, tick, flushSync }) {
		await tick();
		const [a, shift] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '1 + 2 = 3');

		a.click();
		flushSync();
		await tick();
		assert.htmlEqual(p.innerHTML, '1 + 2 = 3');

		shift.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 + 2 = 4');
	}
});

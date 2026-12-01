import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count', 'async.effect-pending.reactive'],
	description: '$effect.pending() is the number of pending async expressions of the nearest boundary, and updates as they settle',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><p>loading</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		const span = () => target.querySelector('span')?.innerHTML;
		assert.equal(span(), 'pending: 0');

		increment.click();
		await tick();
		assert.equal(span(), 'pending: 2');
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');

		shift.click();
		await tick();
		assert.equal(span(), 'pending: 1');

		shift.click();
		await tick();
		assert.equal(span(), 'pending: 0');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});

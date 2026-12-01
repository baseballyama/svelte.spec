import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count'],
	description: '$effect.pending() counts the pending work of the nearest boundary, even when that boundary has no pending snippet: work in an inner boundary without a pending snippet is counted there and not in the outer boundary',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>increment</button><button>shift</button><p>loading</p>',

	async test({ assert, target, tick }) {
		const [increment, shift] = target.querySelectorAll('button');
		const spans = () => [...target.querySelectorAll('span')].map((s) => s.textContent).join(', ');

		shift.click();
		shift.click();
		shift.click();
		await tick();
		assert.equal(spans(), 'inner 0, outer 0');

		increment.click();
		await tick();
		assert.equal(spans(), 'inner 3, outer 0');

		shift.click();
		await tick();
		assert.equal(spans(), 'inner 2, outer 0');

		shift.click();
		await tick();
		assert.equal(spans(), 'inner 1, outer 0');

		shift.click();
		await tick();
		assert.equal(spans(), 'inner 0, outer 0');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});

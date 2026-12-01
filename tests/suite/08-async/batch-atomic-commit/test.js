import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.atomic', 'async.batch.wait'],
	description: 'All DOM changes caused by one update are applied together, once every await expression affected by it has resolved',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><p>0</p><p>0</p><p>0</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		const text = () => [...target.querySelectorAll('p')].map((p) => p.textContent).join(',');

		increment.click();
		await tick();
		assert.equal(text(), '0,0,0');

		shift.click();
		await tick();
		assert.equal(text(), '0,0,0');

		shift.click();
		await tick();
		assert.equal(text(), '1,10,1');
	}
});

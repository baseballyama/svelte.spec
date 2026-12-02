import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count', 'async.effect-pending.reactive', 'async.pending.nearest'],
	description: 'Work inside an inner boundary without a pending snippet counts for $effect.pending() read in that boundary and not for one read in the outer boundary; the count of three concurrent runs decreases as each settles',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>increment</button><button>shift</button><p>loading</p>',

	async test({ assert, target, tick }) {
		const [increment, shift] = target.querySelectorAll('button');
		const head = '<button>increment</button><button>shift</button>';
		shift.click();
		shift.click();
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>0</p><p>0</p><p>0</p><p>inner pending: 0</p><p>outer pending: 0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>0</p><p>0</p><p>0</p><p>inner pending: 3</p><p>outer pending: 0</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>0</p><p>0</p><p>0</p><p>inner pending: 2</p><p>outer pending: 0</p>');

		shift.click();
		await tick();
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>1</p><p>1</p><p>1</p><p>inner pending: 0</p><p>outer pending: 0</p>');
	}
});

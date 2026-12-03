import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.destroyed-work', 'async.effect-pending.count'],
	description: 'When the effect of a pending run is destroyed, its work stops counting for $effect.pending() at once, even though its promise never settles',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>toggle</button><span>0</span>',

	async test({ assert, target, tick }) {
		const [toggle] = target.querySelectorAll('button');
		const [span] = target.querySelectorAll('span');

		toggle.click();
		await tick();
		assert.htmlEqual(span.innerHTML, '1');
		assert.equal(target.querySelector('p'), null);

		toggle.click();
		await tick();
		assert.htmlEqual(span.innerHTML, '0');
		assert.equal(target.querySelector('p'), null);
	}
});

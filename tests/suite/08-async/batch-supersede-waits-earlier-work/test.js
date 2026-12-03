import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.supersede', 'async.batch.merge', 'async.batch.atomic'],
	description: 'When a later batch evaluates again an async expression that is pending in an earlier batch it overlaps and settles first, it is merged into the earlier batch: the changes wait for the remaining work of the earlier batch, but not for the replaced run, whose outcome is discarded (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const [first, second, f2, g1, f1] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '0 0 f0 g0');

		first.click();
		await tick();
		second.click();
		await tick();

		f2.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 f0 g0');

		g1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 1 f2 g1');

		f1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 1 f2 g1');
	}
});

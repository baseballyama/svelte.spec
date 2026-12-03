import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.supersede', 'async.settled.merged'],
	description: 'When a later batch supersedes an earlier one (it reruns the same async expression and settles first), the other state changes of the earlier batch are kept and committed with the later batch; settled() of the earlier batch resolves then; the obsolete run settling afterwards changes nothing (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [first, second, shift, pop] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '0 0 0');

		first.click();
		await tick();
		second.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 0');

		pop.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 2 1');
		await tick();
		assert.deepEqual(logs, ['settled 2 2 1']);

		shift.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 2 1');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.independent', 'async.batch.rebase', 'async.batch.atomic'],
	description: 'A batch that writes no source written by an earlier pending batch is committed alone when its run settles, even though the earlier batch has a pending run of the same expression; the earlier batch then evaluates the expression again with both changes, and its own changes never appear next to a value computed without them (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [first, second, f01, f10, f11] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.deepEqual(logs.splice(0), ['f(0,0)']);

		first.click();
		await tick();
		second.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['f(1,0)', 'f(0,1)']);

		f01.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 1 f(0,1)');
		assert.deepEqual(logs.splice(0), ['f(1,1)']);

		f10.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 1 f(0,1)');

		f11.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '1 1 f(1,1)');
		assert.deepEqual(logs, []);
	}
});

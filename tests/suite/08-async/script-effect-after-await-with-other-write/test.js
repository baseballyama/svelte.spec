import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.effects', 'async.batch.independent'],
	description: 'An effect created by a script after an await runs once, also when another batch commits between the end of the script and the commit of its batch (from the Svelte test async-batch-scheduled-effect-before-commit)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick }) {
		target.querySelector('button').click();
		await new Promise((resolve) => setTimeout(resolve, 0));
		await tick();
		assert.equal(target.querySelector('output').textContent, '1:true');
	}
});

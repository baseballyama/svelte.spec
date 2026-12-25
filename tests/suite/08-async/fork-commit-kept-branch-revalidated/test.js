import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit', 'async.batch.rebase'],
	description: 'A branch that was removed from the document while a fork selects it, and whose state changes afterwards, is brought up to date before the committed fork shows it: the commit waits for the new async work and never shows the old values',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const [resolve, show, fork, hide, update, commit] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		show.click();
		await tick();
		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0 0</p>');

		fork.click();
		await tick();
		hide.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '');

		update.click();
		await tick();
		commit.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '');

		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 1</p>');
	}
});

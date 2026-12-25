import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.wait', 'transition.outro.resume', 'if.update.resume-outro', 'transition.outro.nested-change'],
	description: 'When one effect changes nested blocks and a later effect of the same flush removes the enclosing branch, the branch plays its outro unchanged, and shows the change when it is selected again (client only: transitions)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true, // svelte 5.59.2 throws in the middle of the flush and leaves its batch behind (sec-annex-f-outro-deferred-commit)

	test({ target, assert, flushSync, raf }) {
		const [hide, show] = target.querySelectorAll('button');
		const output = target.querySelector('output');
		const p = output.querySelector('p');
		raf.tick(100);

		hide.click();
		flushSync();
		assert.equal(output.textContent.trim(), 'old');

		show.click();
		flushSync();
		raf.tick(500);
		assert.equal(output.querySelector('p'), p);
		assert.equal(output.textContent.trim(), 'new');
	}
});

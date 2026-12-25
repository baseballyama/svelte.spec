import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.count', 'async.batch.atomic'],
	description: 'When the runs of a batch settle, the resolved content and the count of $effect.pending() (0) are shown by the same commit: the new content is never in the DOM with a count that still includes its runs (from the Svelte test async-effect-pending-commit)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, window }) {
		const [increment, resolve] = target.querySelectorAll('button');
		resolve.click();
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<h2>title 0</h2><p>0</p>');

		const seen = [];
		const observer = new window.MutationObserver(() => {
			seen.push(output.querySelector('h2').textContent + ', ' + output.querySelector('p').textContent);
		});
		observer.observe(output, { childList: true, subtree: true, characterData: true });
		increment.click();
		await tick();
		resolve.click();
		await tick();
		observer.disconnect();

		assert.htmlEqual(output.innerHTML, '<h2>title 1</h2><p>0</p>');
		assert.deepEqual(seen.filter((s) => s.startsWith('title 1')), ['title 1, 0']);
	}
});

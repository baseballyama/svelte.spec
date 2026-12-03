import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed-throws', 'effect.pre.init'],
	description:
		'A component in the failed snippet whose $effect.pre throws on its first run, which happens while the failed snippet is created: the exception goes to the enclosing boundary, not to the boundary whose failed snippet it is (as sveltejs/svelte error-boundary-17)',
	kind: 'runtime',
	html: '<div>content before</div> 0 <button>+</button><div>content after</div>',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['inner onerror too high', 'outer onerror too high']);
		assert.htmlEqual(target.innerHTML, '<div>content before</div><p>outer failed too high</p><div>content after</div>');
	}
});

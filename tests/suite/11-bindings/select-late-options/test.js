import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change', 'bind.select.no-match'],
	description: 'A bound select with no options keeps its bound value; when matching options are added later the matching option is selected (from the Svelte test binding-select-late-2)',
	kind: 'runtime',
	html: '<select></select><button>load</button><p>selected: two</p>',

	async test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		const options = [...target.querySelectorAll('option')];
		assert.deepEqual(options.map((o) => o.selected), [false, true, false]);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'selected: two');
	}
});

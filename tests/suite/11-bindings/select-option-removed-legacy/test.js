import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change', 'bind.select.initial-undefined'],
	description: 'When the selected option is removed, the select ends with no option selected (the browser default would select another option) and the bound value is kept, in legacy mode (from the Svelte test binding-select-unmatched-3)',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>remove a</button><p>selected: a</p><select><option>a</option><option>b</option><option>c</option></select>',
	ssrHtml: '<button>remove a</button><p>selected: </p><select><option>a</option><option>b</option><option>c</option></select>',

	async test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [select] = target.querySelectorAll('select');
		const [p] = target.querySelectorAll('p');
		assert.equal(select.selectedIndex, 0);

		button.click();
		flushSync();
		// the options change is observed no later than the end of the next task
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.options.length, 2);
		assert.equal(select.selectedIndex, -1);
		assert.equal(select.value, '');
		assert.equal(p.textContent, 'selected: a');
	}
});

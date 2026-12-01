import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.select.no-match', 'bind.select.option-text-value', 'bind.select.change-event', 'bind.server.select'],
	description: 'A bound single select selects the first option whose value equals the bound value, selects nothing when none does, and writes the selected option value on change',
	kind: 'runtime',
	ssrHtml: '<select><option value="a">A</option><option value="b" selected>B</option><option>c</option></select><button>c</button><button>none</button><output>b</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [c, none] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, 1);

		c.click();
		flushSync();
		assert.equal(select.selectedIndex, 2);

		none.click();
		flushSync();
		assert.equal(select.selectedIndex, -1);

		select.options[0].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'a');
	}
});

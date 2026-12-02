import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.select.change-event', 'bind.server.select'],
	description: 'The options of a bound select include options inside optgroup elements (from the Svelte test binding-select-optgroup)',
	kind: 'runtime',
	ssrHtml: '<select><optgroup label="x"><option>a</option><option selected>b</option></optgroup><optgroup label="y"><option>c</option></optgroup></select><button>c</button><output>b</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, 1);
		button.click();
		flushSync();
		assert.equal(select.selectedIndex, 2);
		select.options[0].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'a');
	}
});

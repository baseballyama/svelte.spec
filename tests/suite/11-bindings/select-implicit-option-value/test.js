import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.select.value-identity', 'bind.server.select'],
	description: 'An option whose content is a single expression tag has the value of that expression as option value, without conversion to a String (from the Svelte test binding-select-implicit-option-value)',
	kind: 'runtime',
	ssrHtml: '<select><option>1</option><option selected>2</option><option>3</option></select><p>foo: number 2</p>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [p] = target.querySelectorAll('p');
		assert.equal(select.selectedIndex, 1);
		select.options[2].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(p.textContent, 'foo: number 3');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.select.value-identity'],
	description: 'An option whose value is null is selected while the bound value is null, and objects given as option values are matched by identity (from the Svelte test binding-select-null-placeholder)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [a, reset] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, 0);
		assert.equal(select.checkValidity(), false);
		a.click();
		flushSync();
		assert.equal(select.selectedIndex, 1);
		assert.equal(select.checkValidity(), true);
		select.options[2].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'b');
		reset.click();
		flushSync();
		assert.equal(select.selectedIndex, 0);
	}
});

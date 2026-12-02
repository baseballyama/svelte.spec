import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.no-match', 'bind.select.initial-undefined'],
	description: 'Changing the bound value of a single select to undefined after the binding has been set up selects no option and does not assign the bound value',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, 1);
		button.click();
		flushSync();
		assert.equal(select.selectedIndex, -1);
		assert.equal(output.textContent, 'undefined');
	}
});

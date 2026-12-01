import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.change-event'],
	description: 'If no option is selected when change fires, the bound value becomes the value of the first option that is not disabled',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, -1);
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'b');
	}
});

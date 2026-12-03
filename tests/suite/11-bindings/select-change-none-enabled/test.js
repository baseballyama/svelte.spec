import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.change-event'],
	description: 'If no option is selected when change fires and no option is enabled (every option disabled, or no options), the bound value becomes null (client and hydrate: the change event is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.selectedIndex, -1);
		assert.equal(output.textContent, 'none none');
		a.dispatchEvent(new window.Event('change'));
		b.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'null null');
	}
});

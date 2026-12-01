import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.value-identity'],
	description: 'Option values are the values of their value attribute without string conversion; the binding receives the identical object',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, 1);
		select.options[0].selected = true;
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'true false');
	}
});

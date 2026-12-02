import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.input-event', 'bind.checked.change-event', 'bind.server.value', 'bind.server.checked'],
	description: 'With experimental.async enabled, bindings that do not depend on asynchronous work behave as without it',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<input value="a" /><input type="checkbox" /><output>a false</output>',

	test({ target, assert, flushSync }) {
		const [input, box] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'a');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		box.click();
		flushSync();
		assert.equal(output.textContent, 'b true');
	}
});

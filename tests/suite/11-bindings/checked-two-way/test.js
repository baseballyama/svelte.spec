import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.initial', 'bind.checked.nullish', 'bind.checked.change-event', 'bind.server.checked'],
	description: 'bind:checked sets checked to the truthiness of the bound value, writes false back for a nullish value, and writes checked back on change',
	kind: 'runtime',
	ssrHtml: '<input type="checkbox" checked /><input type="checkbox" /><input type="checkbox" /><button>toggle</button><output>true undefined 0</output>',

	test({ target, assert, flushSync }) {
		const [a, b, c] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.checked, true);
		assert.equal(b.checked, false);
		assert.equal(c.checked, false);
		assert.equal(output.textContent, 'true false 0');

		button.click();
		flushSync();
		assert.equal(a.checked, false);
		assert.equal(c.checked, true);

		b.checked = true;
		b.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'false true yes');
	}
});

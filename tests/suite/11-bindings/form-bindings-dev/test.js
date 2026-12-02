import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.input-event', 'bind.checked.change-event', 'bind.group.radio', 'bind.group.checkbox', 'bind.select.change-event', 'bind.select.multiple'],
	description: 'Form bindings behave the same in development mode and emit no runtime warning for valid values',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	ssrHtml: '<input value="t" /><input type="checkbox" checked /><input type="radio" value="a" /><input type="radio" value="b" checked /><input type="checkbox" value="a" checked /><input type="checkbox" value="b" /><select><option>x</option><option selected>y</option></select><select multiple><option selected>x</option><option>y</option></select><output>t true b a y x</output>',

	test({ target, assert, flushSync }) {
		const [text, box, ra, rb, ca, cb] = target.querySelectorAll('input');
		const [single, many] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(text.value, 't');
		assert.equal(box.checked, true);
		assert.deepEqual([ra.checked, rb.checked, ca.checked, cb.checked], [false, true, true, false]);
		assert.equal(single.value, 'y');
		assert.deepEqual([...many.options].map((o) => o.selected), [true, false]);

		text.value = 'u';
		text.dispatchEvent(new window.Event('input', { bubbles: true }));
		box.click();
		ra.click();
		cb.click();
		single.options[0].selected = true;
		single.dispatchEvent(new window.Event('change', { bubbles: true }));
		many.options[1].selected = true;
		many.dispatchEvent(new window.Event('change', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'u false a a+b x x+y');
	}
});

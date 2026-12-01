import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.default-value-plain'],
	description: 'Without a static value or checked attribute, defaultValue and defaultChecked are assigned as properties, so a pristine control follows them',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [text, checkbox] = target.querySelectorAll('input');
		assert.equal(text.defaultValue, 'x');
		assert.equal(text.value, 'x');
		assert.equal(checkbox.defaultChecked, false);
		assert.equal(checkbox.checked, false);
		target.querySelector('button').click();
		flushSync();
		assert.equal(text.defaultValue, 'y');
		assert.equal(text.value, 'y');
		assert.equal(checkbox.defaultChecked, true);
		assert.equal(checkbox.checked, true);
	}
});

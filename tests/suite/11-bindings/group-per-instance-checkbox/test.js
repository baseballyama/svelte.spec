import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.per-instance'],
	description: 'Checkboxes with the same bind:group directive in two instances of a component are in different binding groups: checking one replaces the bound array',
	kind: 'runtime',
	html: '<input type="checkbox" value="a" /><input type="checkbox" value="b" /><output>[]</output>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');

		a.click();
		flushSync();
		assert.equal(output.textContent, '["a"]');

		b.click();
		flushSync();
		assert.equal(output.textContent, '["b"]');
		assert.equal(a.checked, false);
		assert.equal(b.checked, true);
	}
});

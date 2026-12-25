import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.spread', 'html.select.multiple-dynamic'],
	description: 'A `select` that gets `multiple` from a spread attribute keeps the selection its options set: every option with the `selected` attribute, or none',
	kind: 'runtime',

	test({ assert, target }) {
		const [declared, none] = target.querySelectorAll('select');
		const selected = (select) => [...select.selectedOptions].map((o) => o.value);
		assert.equal(declared.multiple, true);
		assert.deepEqual(selected(declared), ['a', 'b']);
		assert.deepEqual(selected(none), []);
	}
});

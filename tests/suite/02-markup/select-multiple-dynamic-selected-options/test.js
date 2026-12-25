import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.boolean', 'html.select.multiple-dynamic'],
	description: 'A `select` whose `multiple` attribute is an expression that is initially true starts with every option that has the `selected` attribute selected, and with none if there is no such option',
	kind: 'runtime',

	test({ assert, target }) {
		const [declared, none] = target.querySelectorAll('select');
		const selected = (select) => [...select.selectedOptions].map((o) => o.value);
		assert.equal(declared.multiple, true);
		assert.deepEqual(selected(declared), ['a', 'b']);
		assert.deepEqual(selected(none), []);
	}
});

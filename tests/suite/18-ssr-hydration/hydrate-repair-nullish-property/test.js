import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'attr.runtime.value-property', 'attr.runtime.checked-property'],
	description:
		'When the client value of the value (checked) attribute of an input is null or undefined, hydration sets the property to the empty String (false), whatever the server rendered (hydrate only: hydrates with values that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert }) {
		delete globalThis.__hydrate_repair_nullish_property;
		const inputs = [...target.querySelectorAll('input')];
		assert.deepEqual(
			inputs.map((input) => (input.type === 'checkbox' ? input.checked : input.value)),
			['', '', false, false]
		);
	}
});

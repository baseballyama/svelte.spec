import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description:
		'When the client value of the value (checked) key of a spread object of an input is null or undefined, hydration sets the property to the empty String (false): the attribute that the server rendered is not a default value of the element (hydrate only: hydrates with values that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert }) {
		delete globalThis.__hydrate_repair_nullish_property_spread;
		const inputs = [...target.querySelectorAll('input')];
		assert.deepEqual(
			inputs.map((input) => (input.type === 'checkbox' ? input.checked : input.value)),
			['', '', false, false]
		);
	}
});

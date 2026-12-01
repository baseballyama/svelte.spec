import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.option.value","html.select.value"],
	description: "option value attributes keep the original value for select value matching",
	kind: "runtime",
	test: ({ target, assert }) => {
		const select = target.querySelector('select');
		assert.equal(select.selectedIndex, 1);
		assert.equal(target.querySelectorAll('option')[1].value, '2');
	}
});

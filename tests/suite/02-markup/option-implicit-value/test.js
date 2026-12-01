import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.option.implicit-value"],
	description: "An option whose content is a single expression uses its unconverted value",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('select').selectedIndex, 1);
		assert.equal(target.querySelectorAll('option')[1].textContent, '2');
	}
});

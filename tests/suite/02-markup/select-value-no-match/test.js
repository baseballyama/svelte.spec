import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.value"],
	description: "A select value that matches no option selects nothing; the value attribute is not set",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		const select = target.querySelector('select');
		assert.equal(select.selectedIndex, -1);
		assert.ok(!select.hasAttribute('value'));
	}
});

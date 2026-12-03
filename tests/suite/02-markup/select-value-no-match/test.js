import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.value"],
	description: "A select value that matches no option selects nothing; the value attribute is not set (on the client, and after hydration of server output in which no option has the selected attribute)",
	kind: "runtime",
	test: ({ target, assert }) => {
		const select = target.querySelector('select');
		assert.equal(select.selectedIndex, -1);
		assert.ok(!select.hasAttribute('value'));
	}
});

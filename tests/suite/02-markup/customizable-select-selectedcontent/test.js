import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.customizable-select.selectedcontent"],
	description: "selectedcontent is rendered inside the select",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		assert.ok(target.querySelector('select'));
		assert.equal(target.querySelector('option').textContent, 'a');
	}
});

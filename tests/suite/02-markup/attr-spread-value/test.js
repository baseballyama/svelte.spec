import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.spread.value"],
	description: "A spread value property sets the value property of an input",
	kind: "runtime",
	ssrHtml: "<input value=\"v\">",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('input').value, 'v');
	}
});

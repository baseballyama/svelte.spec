import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.collapse-between"],
	description: "White space between elements, and between text and elements, collapses to one space",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').innerHTML, '<b>a</b> <b>b</b>x <i>c</i>');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag","html.autoclose.warning-start"],
	description: "An li start tag closes an open li",
	kind: "runtime",
	html: "<ul><li>one</li> <li>two</li></ul>",
	warnings: ["element_implicitly_closed","element_implicitly_closed"],
	test: ({ target, assert }) => {
		assert.equal(target.querySelectorAll('ul > li').length, 2);
	}
});

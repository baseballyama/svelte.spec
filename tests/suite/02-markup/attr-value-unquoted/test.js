import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.unquoted"],
	description: "Unquoted values end at white space or `>`; `/` not followed by `>` is part of the value",
	kind: "runtime",
	html: "<div a=\"x/y\" b=\"1\"></div><span c=\"z\"></span>",
	warnings: ["element_invalid_self_closing_tag"],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('span').getAttribute('c'), 'z');
	}
});

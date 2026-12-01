import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.quoted"],
	description: "Quoted values may contain white space, `<`, `>`, `=` and the other quote",
	kind: "runtime",
	html: "<div a=\"x <y> = 'z'\" b='\"q\" r'></div>",
	test: ({ target, assert }) => {
		const div = target.querySelector('div');
		assert.equal(div.getAttribute('a'), "x <y> = 'z'");
		assert.equal(div.getAttribute('b'), '"q" r');
	}
});

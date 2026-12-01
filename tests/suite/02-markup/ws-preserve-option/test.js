import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.preserve-option"],
	description: "preserveWhitespace keeps all white space",
	kind: "runtime",
	compileOptions: {"preserveWhitespace":true},
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').innerHTML, '  <b>a</b>  \n  <b>b</b>  ');
	}
});

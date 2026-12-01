import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.only-child"],
	description: "With experimental.async, an HTML tag that is the only child of an element but reads a binding that depends on a top-level await is not sole: its value is parsed in a template element (no implicit tbody). Client only: the server output is reparsed by the HTML parser",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"experimental":{"async":true}},

	async test({ target, assert, tick }) {
		for (let i = 0; i < 10 && !target.querySelector('tr'); i++) await tick();
		assert.htmlEqual(target.innerHTML, '<table><tr><td>y</td></tr></table>');
	}
});

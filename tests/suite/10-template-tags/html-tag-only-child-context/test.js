import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.only-child"],
	description: "When an HTML tag is the only child of an element, its value is parsed with that element as the fragment parsing context (a tr inside a table gets an implicit tbody); otherwise (a sibling, or a svelte:element parent) it is parsed in a template element (client only: the server output is reparsed by the HTML parser)",
	kind: "runtime",
	modes: ["client"],
	html: "<table><tbody><tr><td>x</td></tr></tbody></table><table><tr><td>y</td></tr><tbody><tr><td>z</td></tr></tbody></table><table><tr><td>w</td></tr></table>"
});

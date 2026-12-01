import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.in-tags","notation.ws.ideographic-space","notation.ws.nbsp","notation.ws.line-separators","notation.ws.bom"],
	description: "Non-ASCII white space code points separate the parts of start tags and end tags",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<p class=\"a\" title=\"t\">x</p><input>"
});

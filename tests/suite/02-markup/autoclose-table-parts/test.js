import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "td closes an open td; an end tag closes the open td in between",
	kind: "runtime",
	html: "<table><tbody><tr><td>a</td><td>b</td></tr><tr><td>c</td></tr></tbody></table>",
	warnings: ["element_implicitly_closed","element_implicitly_closed"]
});

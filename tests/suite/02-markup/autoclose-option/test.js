import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "option is closed by option and optgroup",
	kind: "runtime",
	html: "<select><option>a</option><option>b</option><optgroup label=\"g\"><option>c</option></optgroup></select>",
	warnings: ["element_implicitly_closed","element_implicitly_closed","element_implicitly_closed"]
});

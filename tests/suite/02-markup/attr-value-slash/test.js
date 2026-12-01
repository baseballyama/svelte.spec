import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.slash"],
	description: "`a=/>` gives the value `/` and the start tag is not self-closing",
	kind: "runtime",
	html: "<div a=\"/\">x</div>"
});

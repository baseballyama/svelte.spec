import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.eval.single-expression"],
	description: "A single expression, quoted or not, is not converted to a String (null removes the attribute)",
	kind: "runtime",
	html: "<div d=\"1\"></div>"
});

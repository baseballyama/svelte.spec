import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.stringify","markup.expression-tag.nullish"],
	description: "Values are converted with ToString; undefined and null render as empty",
	kind: "runtime",
	html: "<p>[][][false][0][NaN][1,2,3][[object Object]][1]</p>"
});

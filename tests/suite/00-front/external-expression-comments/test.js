import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.expression.comments"],
	description: "Comments, including comments containing }, may surround a template expression",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>1|2|3</p>"
});

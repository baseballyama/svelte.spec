import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.reserved-start","markup.expression-tag.syntax"],
	description: "`{//` and `{/*` start an expression tag whose expression is preceded by a comment",
	kind: "runtime",
	html: "<p>12</p>"
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.shorthand"],
	description: "`{name}` is `name={name}`",
	kind: "runtime",
	html: "<div title=\"t\" id=\"i\"></div>"
});

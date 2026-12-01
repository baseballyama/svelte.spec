import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.comments"],
	description: "JavaScript comments between attributes are ignored",
	kind: "runtime",
	html: "<div a=\"1\" c=\"3\"></div>"
});

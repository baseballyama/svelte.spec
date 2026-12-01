import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.evaluate-once", "decl.state"],
	description: "On the server declaration tags are evaluated in order and state declarations have their initial values",
	kind: "ssr",
	html: "<p>5 10 6</p>"
});

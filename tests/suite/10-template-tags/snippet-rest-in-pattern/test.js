import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.rest-parameter", "snippet.params.destructuring"],
	description: "A rest element inside a destructuring parameter is allowed",
	kind: "runtime",
	html: "<p>1 b,c 1 2</p>"
});

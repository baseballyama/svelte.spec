import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.named"],
	description: "A snippet can be passed to a component as an ordinary attribute value",
	kind: "runtime",
	html: "<p><b>x</b></p>"
});

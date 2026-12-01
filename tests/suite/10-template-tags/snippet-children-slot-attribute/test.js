import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children"],
	description: "An element with a slot attribute in component content is not implicit children content",
	kind: "runtime",
	html: "<p>[]</p>"
});

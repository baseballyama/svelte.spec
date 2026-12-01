import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children-whitespace"],
	description: "Content that consists only of white space, comments and snippet blocks does not create a children prop",
	kind: "runtime",
	html: "<p>false</p><p>false</p><p>false</p><p>true</p>"
});

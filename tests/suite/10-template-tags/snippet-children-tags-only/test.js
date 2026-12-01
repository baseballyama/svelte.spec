import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children"],
	description: "Content that consists only of a const tag or a declaration tag still produces a children prop",
	kind: "runtime",
	html: "<p>function</p><p>function</p><p>undefined</p>"
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children", "snippet.props.children-whitespace"],
	description: "Text consisting only of a code point outside [ \\t\\r\\n] (U+2003) is implicit children content",
	kind: "runtime",
	html: "<p>[ ]</p>"
});

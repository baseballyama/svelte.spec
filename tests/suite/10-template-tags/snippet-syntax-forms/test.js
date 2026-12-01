import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax", "snippet.params.destructuring", "snippet.params.defaults"],
	description: "Snippet parameters may be destructured, have defaults and a trailing comma; white space around the parameter list is allowed",
	kind: "runtime",
	html: "<p>1 2 4 5 6+7</p> <p>1 3 8 9 </p>"
});

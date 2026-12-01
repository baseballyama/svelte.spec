import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.function", "snippet.value.identity"],
	description: "A snippet is a function, and evaluating its name repeatedly yields the same value",
	kind: "runtime",
	html: "<p>function true</p>"
});

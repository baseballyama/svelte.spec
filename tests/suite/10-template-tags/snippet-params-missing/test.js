import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.values"],
	description: "Parameters without a corresponding argument are undefined",
	kind: "runtime",
	html: "<p>undefined undefined</p><p>1 undefined</p><p>1 2</p>"
});

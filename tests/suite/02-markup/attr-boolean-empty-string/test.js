import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.boolean"],
	description: "The empty String makes a boolean attribute present, as in markup and server rendering (expected to fail on the reference client, which applies it through the property)",
	kind: "runtime",
	html: "<input required=\"\">"
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.stringified","attr.server.serialize"],
	description: "Non-String values of attributes without a property are converted to Strings",
	kind: "runtime",
	html: "<div data-a=\"false\" data-b=\"true\" data-c=\"0\" aria-hidden=\"true\" data-d=\"1,2\"></div>"
});

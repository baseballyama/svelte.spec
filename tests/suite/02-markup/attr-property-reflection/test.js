import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.property","attr.server.translate"],
	description: "Non-String values of attributes with a property are applied through the property",
	kind: "runtime",
	html: "<div translate=\"no\" draggable=\"true\" spellcheck=\"false\"></div><div hidden=\"\" translate=\"yes\"></div>"
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.event-not-attribute"],
	description: "Event handler attributes are not set as DOM attributes nor serialized",
	kind: "runtime",
	html: "<button>x</button><div></div>"
});

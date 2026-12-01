import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.noscript","markup.element.server"],
	description: "noscript content is not created on the client but is rendered on the server",
	kind: "runtime",
	modes: ["client","server"],
	html: "<noscript></noscript>",
	ssrHtml: "<noscript><p>no js</p></noscript>"
});

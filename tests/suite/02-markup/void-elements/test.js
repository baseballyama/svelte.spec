import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.void.no-content","markup.element.server"],
	description: "Void elements have no content or end tag, with or without `/>`",
	kind: "runtime",
	html: "<div>a<br>b<br>c<hr><input value=\"x\"><img alt=\"\"></div>"
});

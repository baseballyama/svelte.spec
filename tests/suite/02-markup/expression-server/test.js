import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.server"],
	description: "Server rendering outputs the evaluated and escaped text run",
	kind: "ssr",
	html: "<p>&lt;a&gt; &amp; 1</p>"
});

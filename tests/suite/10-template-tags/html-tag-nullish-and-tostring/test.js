import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.nullish", "html-tag.tostring", "html-tag.server"],
	description: "undefined and null insert nothing; other values are converted with ToString",
	kind: "runtime",
	html: "<p>[][][42][<em>o</em>][false]</p>"
});

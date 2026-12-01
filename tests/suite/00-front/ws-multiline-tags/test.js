import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.line-terminators-in-tags","notation.tests.whitespace-insignificant"],
	description: "Block tags and start tags may span several lines",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<ul class=\"list\"><li data-i=\"0\">a</li><li data-i=\"1\">b</li></ul>"
});

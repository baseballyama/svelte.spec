import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking","effect.server"],
	description: "$effect.tracking() is false at the top level of the instance script and inside untrack, true in a $effect.pre and in a template expression; on the server it is false everywhere (ported from runtime-runes/effect-tracking)",
	kind: "runtime",
	html: "<p>false</p><p>true</p><p>true</p><p>false</p>",
	ssrHtml: "<p>false</p><p>false</p><p>false</p><p>false</p>"
});

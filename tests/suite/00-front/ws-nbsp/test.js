import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.nbsp","notation.ws.optional"],
	description: "U+00A0 is accepted as white space where a tag requires or allows white space",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p><b>if</b><i>a0</i><u>h</u></p>"
});

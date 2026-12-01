import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.narrow-nbsp","notation.ws.optional"],
	description: "U+202F is accepted as white space where a tag requires or allows white space",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p><b>if</b><i>a0</i><u>h</u></p>"
});

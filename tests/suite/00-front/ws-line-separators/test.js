import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.line-separators","notation.ws.optional"],
	description: "U+2028 and U+2029 is accepted as white space where a tag requires or allows white space",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u></p>"
});

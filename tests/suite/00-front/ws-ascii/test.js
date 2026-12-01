import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.ascii","notation.ws.optional"],
	description: "U+0009, U+000A, U+000B, U+000C, U+000D and U+0020 is accepted as white space where a tag requires or allows white space",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u></p>"
});

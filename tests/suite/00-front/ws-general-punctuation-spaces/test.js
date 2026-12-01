import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.general-punctuation-spaces","notation.ws.optional"],
	description: "U+2000 to U+200A is accepted as white space where a tag requires or allows white space",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u><b>if</b><i>a0</i><u>h</u></p>"
});

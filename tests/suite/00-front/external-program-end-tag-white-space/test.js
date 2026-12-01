import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.end-tag"],
	description: "The script end tag may contain white space, including a line terminator, before >",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>ok</p>"
});

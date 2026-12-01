import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.lexical-declaration.match"],
	description: "let and const declarations in declaration tags, with several declarators and with ; or a line terminator before }",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>12345</p>"
});

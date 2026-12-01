import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.start"],
	description: "Identifiers may start with an ID_Start code point, $ or _",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>0</span><span>0</span><span>0</span><span>0</span><span>s</span>"
});

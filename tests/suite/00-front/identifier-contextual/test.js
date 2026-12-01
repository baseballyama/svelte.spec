import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.contextual"],
	description: "Contextual keywords and undefined / NaN / Infinity are identifiers",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>as</span><span>async</span><span>from</span><span>get</span><span>of</span><span>set</span><i>0</i><i>0</i><i>0</i>"
});

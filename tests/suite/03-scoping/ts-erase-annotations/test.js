import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.annotations"],
	description: "Annotations, this parameters and class member modifiers are removed; the fields remain",
	kind: 'runtime',
	html: "<p>x,y,z,w|2|a|constructor|3</p>"
});

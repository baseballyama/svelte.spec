import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.update"],
	description: "Update expressions on a derived evaluate like on an ordinary variable and assign the derived",
	kind: 'runtime',
	html: '<output>0 1 1 0 0 1 2</output>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.name"],
	description: "Attribute names extend to white space, `/`, `>`, quotes or `=`; `,` and `` ` `` are part of the name",
	kind: "runtime",
	modes: ["server"],
	html: "<div a,b=\"1\" c`d=\"\"></div>"
});

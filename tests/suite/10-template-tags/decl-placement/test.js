import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.placement", "decl.scope"],
	description: "Declaration tags are accepted in every kind of fragment; a declaration inside an element is local to it",
	kind: "runtime",
	html: "<p>hello</p><div><span>hi</span></div><p>hello</p><i>if</i><i>each1</i><i>key</i><i>snippet</i><i>component</i>"
});

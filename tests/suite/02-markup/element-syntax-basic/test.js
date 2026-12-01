import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.syntax","markup.element.create","markup.fragment.order"],
	description: "Elements nest and render in source order",
	kind: "runtime",
	html: "<div><span>a</span><b>b</b></div><p>c</p>"
});

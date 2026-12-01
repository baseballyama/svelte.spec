import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.syntax.delimiters","text.runtime.node"],
	description: "`>` and `}` may appear literally in text; `<` and `{` are written as references or expressions",
	kind: "runtime",
	html: "<p>a &gt; b } c &lt; d { e {</p>"
});

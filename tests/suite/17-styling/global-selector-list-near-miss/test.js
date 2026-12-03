import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "Near misses of css_global_invalid_selector are accepted: a :global(...) list that is a whole complex selector of a selector list (div, :global(h1, h2, h3)), and commas that are inside :is(...) in the argument of a :global(...) after a combinator",
	kind: 'compile',
	warnings: []
});

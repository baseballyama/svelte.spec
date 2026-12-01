import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.not-prop"],
	description: "Custom property attributes are not props",
	kind: 'runtime',
	html: "<svelte-css-wrapper style=\"display: contents; --color: red;\"><p>title</p></svelte-css-wrapper>"
});

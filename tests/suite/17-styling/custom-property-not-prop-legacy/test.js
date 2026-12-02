import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.not-prop"],
	description: "In legacy mode, custom property attributes are in neither $$props nor $$restProps, also next to a spread",
	kind: 'runtime',
	html: '<svelte-css-wrapper style="display: contents; --color: red;"><p>t|title,id|id</p></svelte-css-wrapper>',
});

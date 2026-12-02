import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.nullish","css.custom-property.server","css.custom-property.wrapper"],
	description: "A custom property with the value 0 or false is set; empty, null and undefined values are not (ported from the reference test runtime-runes/component-css-props-falsy)",
	kind: 'runtime',
	html: '<svelte-css-wrapper style="display: contents; --zero: 0; --one: 1; --f: false;"><div>Hello</div></svelte-css-wrapper>',
});

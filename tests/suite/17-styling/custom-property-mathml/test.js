import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.mathml", "css.custom-property.server"],
	description: "In MathML content the wrapper is a svelte-css-wrapper element with display: contents (server only: jsdom MathML elements have no style property, so the client cannot set the custom properties there)",
	kind: 'ssr',
	html: '<math><svelte-css-wrapper style="display: contents; --x: 1;"><mi>x</mi></svelte-css-wrapper></math>'
});

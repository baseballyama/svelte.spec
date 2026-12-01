import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.custom-properties'],
	description: 'An attribute whose name starts with -- is a CSS custom property for the component, not a prop',
	kind: 'runtime',
	html: '<svelte-css-wrapper style="display: contents; --color: red;"><p>[a=1]</p></svelte-css-wrapper>'
});

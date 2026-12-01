import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'A non-destructured $props() in a custom element without customElement.props warns',
	kind: 'compile-warning',
	compileOptions: { customElement: true },
	warnings: ['custom_element_props_identifier']
});

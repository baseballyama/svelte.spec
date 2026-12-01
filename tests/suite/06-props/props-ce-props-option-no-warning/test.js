import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'customElement.props suppresses custom_element_props_identifier',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});

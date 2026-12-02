import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'A rest-only props pattern warns when the customElement object has no props property (ported from validator/custom-element-props-identifier-rest)',
	kind: 'compile-warning',
	warnings: ['options_missing_custom_element', 'custom_element_props_identifier']
});

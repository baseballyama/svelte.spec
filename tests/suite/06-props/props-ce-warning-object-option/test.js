import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'A customElement option object without a props property does not silence custom_element_props_identifier (ported from validator/custom-element-props-identifier; options_missing_custom_element is emitted because the compile option is not set)',
	kind: 'compile-warning',
	warnings: ['options_missing_custom_element', 'custom_element_props_identifier']
});

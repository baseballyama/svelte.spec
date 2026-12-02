import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'An empty customElement.props object is enough to silence custom_element_props_identifier (ported from validator/custom-element-props-identifier-props-option)',
	kind: 'compile-warning',
	warnings: ['options_missing_custom_element']
});

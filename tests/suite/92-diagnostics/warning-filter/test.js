import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.warning-filter'],
	description: 'A warning for which warningFilter returns false is not reported; the others are',
	kind: 'compile-warning',
	compileOptions: { warningFilter: (warning) => warning.code !== 'a11y_accesskey' },
	warnings: ['a11y_missing_attribute', 'a11y_figcaption_index']
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'In runes mode, dashed legacy names of a11y codes are reported as legacy_code and do not suppress the warnings',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_parent', 'a11y_missing_attribute', 'legacy_code', 'legacy_code']
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore', 'a11y.mode-independent'],
	description: 'In runes mode, dashed a11y codes and misspelled codes do not suppress the warnings, while a valid code followed by prose does (ported from validator/unknown-code)',
	kind: 'compile-warning',
	warnings: ['a11y_misplaced_scope', 'a11y_missing_attribute', 'a11y_missing_attribute', 'legacy_code', 'legacy_code', 'unknown_code']
});

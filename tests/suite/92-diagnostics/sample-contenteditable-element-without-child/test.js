import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content'],
	description: 'Content-editable bindings are accepted (no heading checks apply to p) (ported from validator/a11y-contenteditable-element-without-child)',
	kind: 'compile',
	warnings: []
});

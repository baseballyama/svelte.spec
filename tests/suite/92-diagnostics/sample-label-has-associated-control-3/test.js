import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A label containing a render tag is not reported (ported from validator/a11y-label-has-associated-control-3)',
	kind: 'compile',
	warnings: []
});

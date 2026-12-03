import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A label containing a legacy slot or a component is not reported (ported from validator/a11y-label-has-associated-control-2)',
	kind: 'compile',
	warnings: []
});

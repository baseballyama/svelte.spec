import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.svg-offset-width'],
	description: 'Other dimension bindings on SVG elements are accepted',
	kind: 'compile',
	warnings: []
});

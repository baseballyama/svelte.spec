import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.svg-offset-width'],
	description: 'bind:offsetWidth on an SVG element is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});

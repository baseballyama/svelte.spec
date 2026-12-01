import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.svg-offset-width'],
	description: 'bind:offsetWidth is rejected on an element whose tag name is an SVG element name (font), even outside an svg element',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});

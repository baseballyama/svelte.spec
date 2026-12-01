import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.svg-offset-width'],
	description: 'bind:offsetWidth is accepted on an a element inside svg: a is not an SVG element name',
	kind: 'compile'
});

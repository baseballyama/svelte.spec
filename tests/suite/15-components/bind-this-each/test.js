import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.each'],
	description: 'bind:this on a component inside an each block may bind to an element of an array',
	kind: 'runtime',
	ssrHtml: '<span></span>',
	html: '<span>x,y,z</span>'
});

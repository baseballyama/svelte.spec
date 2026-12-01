import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.omitted', 'bind.this.component'],
	description: 'Server rendering does not assign bind:this on a component; on the client the binding is assigned after mount',
	kind: 'runtime',
	ssrHtml: '<span>initial</span>',
	html: '<span>child</span>'
});

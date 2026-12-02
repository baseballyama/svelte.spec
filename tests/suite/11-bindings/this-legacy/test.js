import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.this.timing'],
	description: 'In legacy mode bind:this assigns the element before onMount callbacks run (from the Svelte test binding-this)',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<canvas></canvas><p>CANVAS</p>',
	ssrHtml: '<canvas></canvas><p>no</p>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.component', 'state.proxy.component-exports'],
	description: 'A component instance object assigned by bind:this to a property of a state proxy is stored as is: its exports are the objects the component exported, not state proxies (from the Svelte test bind-this-component-in-state)',
	kind: 'runtime',
	html: '<p>child</p><output>true</output>',
	ssrHtml: '<p>child</p><output>unset</output>'
});

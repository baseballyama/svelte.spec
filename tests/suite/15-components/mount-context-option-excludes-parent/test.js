import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.mount-option', 'component.mount.context'],
	description: 'A tree mounted with a context option in an onMount callback, where a component context is current, sees exactly the given entries, not the context of that component (the client counterpart of context-render-option-ssr)',
	kind: 'runtime',
	html: '<div><p>false option</p></div>',
	ssrHtml: '<div></div>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.mount-option'],
	description: 'The context option of render, called during the server rendering of another component, provides exactly the given entries: the context of the calling component is not visible (the second part of context.mount-option; ported from server-side-rendering/constructor-prefer-passed-context)',
	kind: 'ssr',
	html: '<div><span>false option</span></div>'
});

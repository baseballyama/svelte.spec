import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.derived', 'decl.placement'],
	description: 'On the server a derived declared by a declaration tag inside an element has the value of its expression (ported from server-side-rendering/declaration-tags-transform)',
	kind: 'ssr',
	html: '<div>number</div>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.self-closing.empty'],
	description: 'A self-closing non-void element (a regular element and a custom element) is empty; the content that follows is its sibling',
	kind: 'runtime',
	html: '<div><span></span>after<x-a></x-a>after</div>'
});

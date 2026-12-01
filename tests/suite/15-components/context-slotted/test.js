import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.parent.render-tree'],
	description: 'A component instantiated in a snippet sees the context of the component that renders the snippet, not of the component that declared it',
	kind: 'runtime',
	html: '<div><p>provider</p></div><p>app</p>'
});

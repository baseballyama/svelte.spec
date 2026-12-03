import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.context-parent'],
	description: 'A tree mounted in a use: action of a component sees the context of that component (the server does not run actions)',
	kind: 'runtime',
	html: '<div><p>main</p></div>',
	ssrHtml: '<div></div>'
});

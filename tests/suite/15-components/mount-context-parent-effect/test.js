import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.context-parent'],
	description: 'A tree mounted in an effect or in an attachment of a component sees the context of that component',
	kind: 'runtime',
	html: '<div><p>effect main</p></div><div><p>attachment main</p></div>',
	ssrHtml: '<div></div><div></div>'
});

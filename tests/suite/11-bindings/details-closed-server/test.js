import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.open', 'bind.server.content'],
	description: 'The server omits the open attribute for a false bound value, and renders the children of a contenteditable element whose bound content is falsy',
	kind: 'ssr',
	html: '<details><summary>s</summary></details><div contenteditable><i>child</i></div>'
});

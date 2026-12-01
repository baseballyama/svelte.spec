import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.content'],
	description: 'textContent and innerText render the escaped String of the server value, and the children only for undefined, null or the empty String; innerHTML renders the value unescaped, and the children when the value is falsy',
	kind: 'ssr',
	html:
		'<div contenteditable="">0</div><div contenteditable="">false</div><div contenteditable="">child</div>' +
		'<div contenteditable="">child</div><div contenteditable="">child</div><div contenteditable="">child</div>' +
		'<div contenteditable="">&lt;b&gt;x&lt;/b&gt;</div><div contenteditable=""><b>x</b></div>'
});

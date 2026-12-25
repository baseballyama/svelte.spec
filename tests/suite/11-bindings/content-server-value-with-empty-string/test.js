import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.content', 'bind.server.textarea'],
	description: 'A server value whose String is empty renders the children, as the empty String does, except for bind:innerHTML, where only a falsy value does',
	kind: 'ssr',
	html: '<div contenteditable="true">child</div> <div contenteditable="true"></div> <textarea>child</textarea>'
});

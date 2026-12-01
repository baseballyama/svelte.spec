import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'The server renders the children of a bound textarea only when the server value is undefined, null or the empty String; 0 and false are rendered as text',
	kind: 'ssr',
	html: '<textarea>0</textarea><textarea>false</textarea><textarea>child</textarea><textarea>child</textarea>'
});

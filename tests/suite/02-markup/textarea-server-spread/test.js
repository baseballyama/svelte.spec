import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.textarea.server', 'html.textarea.server-default-value', 'attr.server.default-value'],
	description: "Server rendering outputs the value or defaultValue that a spread attribute gives to a textarea as its content, and not as an attribute (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],
	html: '<textarea>a</textarea><textarea>b</textarea>',
});

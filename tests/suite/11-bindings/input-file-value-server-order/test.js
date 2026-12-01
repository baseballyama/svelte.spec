import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.file-value'],
	description: 'The server does not render bind:value of a file input when the static type attribute comes after the directive',
	kind: 'ssr',
	html: '<input type="file" />'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.file-value'],
	description: 'The server does not render bind:value of an input whose static type is file',
	kind: 'ssr',
	html: '<input type="file" />'
});

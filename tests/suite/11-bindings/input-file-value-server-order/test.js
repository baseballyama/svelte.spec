import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.file-value'],
	description: 'The server does not render bind:value of a file input when the static type attribute comes after the directive (proposed expected failure: the reference only looks at attributes before the directive and renders value="x")',
	kind: 'ssr',
	html: '<input type="file" />'
});

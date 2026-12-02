import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.omitted', 'bind.server.file-value'],
	description: 'Server rendering outputs nothing for bindings marked no in the server column, nor for bind:value on a file input (from the Svelte test server-side-rendering/bindings-readonly)',
	kind: 'ssr',
	html: '<div></div><audio></audio><video></video><input type="file" /><input type="checkbox" /><img alt="" />'
});

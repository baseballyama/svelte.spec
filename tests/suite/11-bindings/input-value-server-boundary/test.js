import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.value'],
	description: 'Server rendering of bind:value renders the empty String and 0 as attribute values and escapes the value as an attribute (from the Svelte tests bindings-empty-string and bindings-zero)',
	kind: 'ssr',
	html: '<input value="" /><input type="number" value="0" /><input type="range" value="0" /><input value="a&quot;b&amp;c" />'
});

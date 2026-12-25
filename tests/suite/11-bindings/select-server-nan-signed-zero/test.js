import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.select', 'html.select.server-compare'],
	description: 'Server rendering of bind:value on a select compares option values as for a value attribute: strict equality for a single select (NaN matches nothing, 0 matches -0), SameValueZero for multiple',
	kind: 'ssr',
	html: '<select><option value="NaN">a</option><option value="1">b</option></select><select><option value="0" selected="">a</option><option value="1">b</option></select><select multiple=""><option value="NaN" selected="">a</option><option value="0" selected="">b</option><option value="1">c</option></select>'
});

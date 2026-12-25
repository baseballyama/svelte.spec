import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.select'],
	description: "Server rendering selects the option that matches the bound value of a select when a component between its options has a component binding (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],
	html: '<select><option value="a">a</option><option value="c">c</option><option value="b" selected="">b</option></select>',
});

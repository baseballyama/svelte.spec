import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.select'],
	description: 'The server marks as selected the option equal to the bound value, or to defaultValue when the bound value is undefined',
	kind: 'ssr',
	html: '<select><option>x</option><option selected>y</option></select><select><option selected>x</option><option>y</option></select>'
});

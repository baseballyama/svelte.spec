import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.server-compare'],
	description: 'Server rendering of a select without `multiple` matches option values with IsStrictlyEqual: -0 matches 0 and NaN matches nothing',
	kind: 'ssr',
	html: '<select><option value="0" selected="">zero</option></select><select><option value="NaN">nan</option></select>'
});

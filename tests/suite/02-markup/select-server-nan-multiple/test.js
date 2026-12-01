import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.server-compare'],
	description: 'Server rendering of a multiple select matches option values with SameValueZero membership: NaN matches NaN and -0 matches 0',
	kind: 'ssr',
	html: '<select multiple=""><option value="NaN" selected="">nan</option><option value="0" selected="">zero</option><option value="1">one</option></select>'
});

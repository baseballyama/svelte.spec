import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.server-compare'],
	description: 'On the server, an option without a value attribute uses its decoded, trimmed text, or the unconverted value of its single expression tag',
	kind: 'ssr',
	html: '<select><option selected="">a&amp;b</option><option>c</option></select><select><option selected="">1</option><option>1</option></select>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value'],
	description: 'On an input, the server renders defaultValue as value and defaultChecked as checked, unless value or checked is also present',
	kind: 'ssr',
	html: '<input value="x"> <input checked="" type="checkbox"> <input value="v"> <input type="checkbox">'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.default-checked'],
	description: 'With a nullish bound value, the server renders defaultChecked as the checked attribute (expected failure: the reference omits the checked attribute)',
	kind: 'ssr',
	html: '<form><input type="checkbox" checked /><input type="checkbox" /></form>'
});

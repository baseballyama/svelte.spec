import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.default-value'],
	description: 'With a nullish bound value, the server renders defaultValue as the value attribute (proposed expected failure: the reference omits the value attribute)',
	kind: 'ssr',
	html: '<form><input value="fallback" /><input value="given" /></form>'
});

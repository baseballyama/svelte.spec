import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.group-nullish'],
	description: 'The server renders a checkbox group member whose bound value is undefined as unchecked, as the client does (proposed expected failure: the reference server throws a TypeError calling includes on undefined)',
	kind: 'ssr',
	html: '<input type="checkbox" value="a" />'
});

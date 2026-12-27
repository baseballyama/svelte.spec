import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.boolean', 'attr.server.serialize'],
	description:
		'On a custom element, server rendering serializes a boolean attribute name with SerializeAttribute: a false value is omitted, although the client sets the attribute to the text false',
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<x-a disabled="false" data-a="false"></x-a><x-a disabled="true"></x-a>',
	ssrHtml: '<x-a data-a="false"></x-a><x-a disabled=""></x-a>'
});

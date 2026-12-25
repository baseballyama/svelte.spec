import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.empty-type', 'event.server.omitted', 'attr.runtime.event-not-attribute'],
	description:
		'An attribute named exactly on with an expression value is an event attribute, so it is neither set as a DOM attribute nor serialized; with a text value it is an ordinary attribute',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div></div><p></p><i on="text"></i>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.boolean-string', 'attr.server.boolean'],
	description: 'On an element with a spread attribute, the empty String makes a boolean attribute present',
	kind: 'runtime',
	html: '<input required=""><input disabled="">'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.server'],
	description: 'During server rendering a dispatcher is a function that does nothing',
	kind: 'ssr',
	html: '<p>function</p>'
});

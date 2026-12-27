import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.server.writeback', 'ssr.bind.rerender'],
	description: 'A value that the server writes back through the setter of a function binding is shown by the whole template of the parent, also before the component element',
	kind: 'runtime',
	html: '<p>5</p><i>5</i><p>5</p>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.bind.rerender'],
	description: 'A value assigned through a chain of two bindings, by a grandchild inside an if block, is reflected in the output of the middle component and of the root, also before the component elements',
	kind: 'runtime',
	html: '<p>inner</p> <i>inner</i> <b>inner</b>'
});

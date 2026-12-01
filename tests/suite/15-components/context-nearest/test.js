import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.get.nearest', 'context.set.own-component', 'context.set.no-effect-on-ancestors'],
	description: 'The closest ancestor that set a key wins; setContext in a component is seen by its own later getContext calls and by its descendants, but not by its ancestors or their other descendants',
	kind: 'runtime',
	html: '<i>outer inner</i><p>inner</p><p>outer</p>'
});

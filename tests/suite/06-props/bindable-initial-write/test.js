import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'bindable.server.writeback'],
	description: 'A value assigned by the child during initialization to a bound prop that was undefined reaches the parent, also in server rendering',
	kind: 'runtime',
	html: '<span>from child</span><p>from child</p><span>from child</span>'
});

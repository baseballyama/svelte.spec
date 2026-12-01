import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.server.writeback'],
	description: 'In server rendering, a bound prop whose parent value was not undefined is not written back to the parent',
	kind: 'ssr',
	html: '<span>from parent</span><p>from child</p><span>from parent</span>'
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client', 'reactivity.error.effect-no-boundary'],
	description:
		'Without a boundary an exception thrown by the expression of a title element propagates out of the flush, and the title is not set (client only: server rendering throws)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true, // the exception ends a flush of the runtime
	test({ target, document, instance, assert }) {
		assert.throws(() => instance.run(target), /oops/);
		assert.equal(document.title, 'before');
	}
});

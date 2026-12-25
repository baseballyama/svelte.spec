import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy', 'lifecycle.onmount.untracked', 'lifecycle.onmount.cleanup', 'component.unmount'],
	description: 'When an instance is destroyed before the flush that would run its effects, neither its onMount nor its onDestroy callbacks run; after that flush, all of them run once',
	kind: 'runtime',
	modes: ['client'],
	props: { run: {} },

	test({ assert, logs, props }) {
		props.run.go();
		assert.deepEqual(logs, [
			'pre',
			'pre teardown',
			'--- 0',
			'pre',
			'onMount',
			'effect',
			'pre teardown',
			'onMount cleanup',
			'onDestroy',
			'effect teardown'
		]);
	}
});

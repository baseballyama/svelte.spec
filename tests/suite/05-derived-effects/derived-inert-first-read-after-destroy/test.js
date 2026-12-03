import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert.unevaluated'],
	description: 'A derived first read after its owner was destroyed is evaluated by that read, records no dependencies, and later reads return that value without evaluating it again and without derived_inert, even after a write to the state it read. Effect roots only exist on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs }) {
		const [destroy, read, write] = target.querySelectorAll('button');
		destroy.click();
		read.click();
		assert.deepEqual(logs, ['eval 1', 2]);
		write.click();
		read.click();
		assert.deepEqual(logs, ['eval 1', 2, 2]);
	}
});

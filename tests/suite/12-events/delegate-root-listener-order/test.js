import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.root-listener-order"],
	description: "A listener added to the mount target after mounting runs after delegated handlers",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		const listener = () => console.log('target listener');
		target.addEventListener('click', listener);
		target.querySelector('button').click();
		target.removeEventListener('click', listener);
		assert.deepEqual(logs, ['onclick', 'target listener']);
	}
});

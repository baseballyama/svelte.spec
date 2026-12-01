import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.files'],
	description: 'Assigning a FileList to the bound value sets the files property of the input',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		a.dispatchEvent(new window.Event('change'));
		flushSync();
		const list = a.files;
		let assigned;
		Object.defineProperty(b, 'files', {
			configurable: true,
			get: () => assigned,
			set: (v) => (assigned = v)
		});
		button.click();
		flushSync();
		assert.equal(assigned, list);
	}
});

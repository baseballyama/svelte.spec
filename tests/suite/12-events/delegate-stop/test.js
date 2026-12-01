import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.stop"],
	description: "stopPropagation in a delegated handler stops ancestors and listeners beyond the root",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, document }) {
		const listener = () => console.log('document');
		document.addEventListener('click', listener);
		try {
			const [a, b] = target.querySelectorAll('button');
			a.click();
			b.click();
		} finally {
			document.removeEventListener('click', listener);
		}
		assert.deepEqual(logs, ['button', 'immediate']);
	}
});

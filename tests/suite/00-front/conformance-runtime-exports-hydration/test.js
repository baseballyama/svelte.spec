import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.exports', 'conformance.runtime.exports.hydration'],
	description: 'The hydration profile provides the export hydrate of svelte, a function, in the server and the client runtime (hydrate mode only: the export belongs to the hydration profile)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { runes: true },
	html: '<p>function</p>',
	test({ target, assert }) {
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, 'function');
	}
});

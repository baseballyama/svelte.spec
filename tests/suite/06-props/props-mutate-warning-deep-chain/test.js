import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning', 'props.mutate.proxy'],
	description: 'In development mode, mutating through a member chain longer than one key warns when every value before the last key is a state proxy, and does not warn when one of them is not (no server mode: the test clicks buttons)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>proxy chain</button><button>plain intermediate</button><p>0</p>',

	test({ target, assert, flushSync, warnings }) {
		const [chain, plain] = target.querySelectorAll('button');
		plain.click();
		flushSync();
		assert.deepEqual(warnings, []);
		chain.click();
		flushSync();
		assert.deepEqual(warnings, ['ownership_invalid_mutation']);
		assert.equal(target.querySelector('p').textContent, '1');
	},

	runtimeWarnings: ['ownership_invalid_mutation']
});

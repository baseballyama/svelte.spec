import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning'],
	description: 'Mutating the fallback of a prop for which the parent passes undefined does not warn; mutating the state that the parent passes later does',
	kind: 'runtime',
	compileOptions: { dev: true },
	level: 'diagnostic',
	html: '<button>1</button><button>pass</button>',
	runtimeWarnings: ['ownership_invalid_mutation'],
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, warnings }) {
		const [mutate, pass] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.equal(mutate.textContent, '2');
		assert.deepEqual(warnings, []);
		pass.click();
		flushSync();
		mutate.click();
		flushSync();
		assert.equal(mutate.textContent, '6');
	}
});

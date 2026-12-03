import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.unsafe-mutation', 'derived.unsafe-mutation.exceptions'],
	description: 'In development mode, in one component, a derived that writes primitive state declared outside it throws state_unsafe_mutation when a block first reads it, while a derived that writes primitive state created during its own evaluation does not throw (svelte sample side-effect-derived-primitive). Not in server mode: the deriveds are only read after clicks',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation',
	test({ assert, target, flushSync }) {
		const [external, internal] = target.querySelectorAll('button');
		let error;
		try {
			external.click();
			flushSync();
		} catch (e) {
			error = e;
		}
		assert.ok(error);
		assert.doesNotThrow(() => {
			internal.click();
			flushSync();
		});
		assert.ok(target.innerHTML.includes('<button>internal</button>'));
		throw error;
	}
});

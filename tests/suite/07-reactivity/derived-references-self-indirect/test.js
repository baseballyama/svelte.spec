import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.self-reference'],
	description: 'In development mode, a derived that reads itself through another derived throws derived_references_self; here the exception escapes the flush of the template effect that reads it (client and hydrate: the check is made by the client runtime when the template effect re-runs, and the server render does not read the cycle)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>inc</button><p>0</p>',
	runtimeError: 'derived_references_self',
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});

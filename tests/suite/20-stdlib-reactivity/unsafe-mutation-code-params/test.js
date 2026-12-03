import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation'],
	description: 'SvelteURLSearchParams.prototype.append on a SvelteURLSearchParams created outside a derived, called while the derived is evaluated, throws an error with code state_unsafe_mutation that escapes the update (no server mode: the server variant has no reactions, and the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><p>idle</p>',

	// the error escapes the flush, so the harness reads its code with adapter.errorCode
	runtimeError: 'state_unsafe_mutation',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});

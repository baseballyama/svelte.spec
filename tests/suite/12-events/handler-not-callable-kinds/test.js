import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.not-callable'],
	description: 'Production mode: true, 0, the empty String, a Symbol and a plain object without call or apply as handler values each throw a TypeError at dispatch, for delegated and non-delegated types',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'event_test_type_error',
	test({ target, assert, window }) {
		const reported = [];
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			for (const id of ['bool', 'zero', 'empty']) target.querySelector('#' + id).click();
			for (const id of ['object', 'symbol']) target.querySelector('#' + id).dispatchEvent(new window.Event('ping'));
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError', 'TypeError', 'TypeError', 'TypeError', 'TypeError']);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.outside'],
	description: 'getContext called during initialization works, but called after an await in a function started during initialization it throws lifecycle_outside_component (no server mode: the error happens after the server has rendered)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>value</p><output></output>',

	// the rejection is unhandled, so the harness reads its code with adapter.errorCode
	runtimeError: 'lifecycle_outside_component',

	async test({ target, assert, flushSync, tick }) {
		await tick();
		await new Promise((resolve) => setTimeout(resolve, 0));
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '');
	}
});

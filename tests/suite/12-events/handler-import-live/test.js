import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.imports"],
	description: "An imported handler is read at each dispatch, so a reassigned live binding is used",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// one mode only: the module state of handlers.js is shared between modes
	test({ target, assert, logs }) {
		const [button, replace] = target.querySelectorAll('button');
		button.click();
		replace.click();
		button.click();
		assert.deepEqual(logs, ['first', 'second']);
	}
});

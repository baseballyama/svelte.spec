import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.dev-warning"],
	description: "In dev mode, a handler expression with side effects whose value is not a function warns at each dispatch",
	kind: 'runtime',
	
	compileOptions: { runes: true, dev: true },
	runtimeWarnings: ['event_handler_invalid', 'event_handler_invalid'],
	test({ target, assert, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		button.click();
		assert.ok(logs.length >= 1 && logs.every((l) => l === 'called'));
	}
});

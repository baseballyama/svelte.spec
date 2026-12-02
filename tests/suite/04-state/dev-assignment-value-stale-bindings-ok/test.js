import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.assignment-value-stale", "state.dev.assignment-value-stale-statement"],
	description: "(object.items ??= []).push(...) warns once, when the assignment happens; bindings to members of state proxies, function bindings and assignments to non-proxy members do not warn (port of runtime-runes/proxy-coercive-assignment-warning; client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: ['assignment_value_stale'],

	test({ target, assert, flushSync }) {
		const [button1, button2, button3] = target.querySelectorAll('button');
		button1.click();
		flushSync();
		assert.htmlEqual(button1.innerHTML, 'items: []');
		button1.click();
		flushSync();
		assert.htmlEqual(button1.innerHTML, 'items: [0]');
		const input = target.querySelector('input');
		input.checked = true;
		input.dispatchEvent(new window.Event('change', { bubbles: true }));
		flushSync();
		button2.click();
		flushSync();
		button3.click();
		flushSync();
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.late-registration', 'event.attach.delegated'],
	description: 'A component module evaluated after mount through a dynamic import() registers a delegated event type (contextmenu) that no other component of the test uses; its delegated handler runs. Client only: delegated types stay registered for the whole process, so in hydrate mode (which runs after client mode in the same process) the type is already registered and late registration would not be exercised; the test is also vacuous in client mode if a test run earlier in the same worker used contextmenu, which no test sorted before it does.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	async test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		for (let i = 0; i < 50 && !target.querySelector('output').textContent.includes('true'); i++) {
			await new Promise((r) => setTimeout(r, 5));
			flushSync();
		}
		flushSync();
		const [, lazy] = target.querySelectorAll('button');
		assert.equal(lazy.textContent, 'lazy');
		lazy.dispatchEvent(new window.MouseEvent('contextmenu', { bubbles: true }));
		assert.deepEqual(logs, ['lazy contextmenu']);
	}
});

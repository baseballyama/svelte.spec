import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.late-registration', 'event.attach.delegated'],
	description: 'A component module evaluated after mount through a dynamic import() registers a delegated event type (contextmenu) that no other component of the test uses; its delegated handler runs. (Another test run earlier in the same process may have registered the type already; the requirement holds in both cases.) Client and hydrate only: the import happens on interaction.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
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

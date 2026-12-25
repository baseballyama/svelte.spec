import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.root-listener-order', 'event.delegate.late-registration'],
	description: 'A listener that user code added to the mount target before a component registered the delegated type runs before the delegated handlers of that type; a listener added after the registration runs after them (client only: delegated types stay registered for the whole process, so in hydrate mode the type would already be registered)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	isolate: true,

	async test({ target, assert, flushSync, logs, window }) {
		const early = () => console.log('early');
		const late = () => console.log('late');
		target.addEventListener('dblclick', early);
		target.querySelector('p').click();
		for (let i = 0; i < 100 && !target.querySelector('button'); i += 1) {
			await new Promise((r) => setTimeout(r, 10));
			flushSync();
		}
		target.addEventListener('dblclick', late);
		target.querySelector('button').dispatchEvent(new window.MouseEvent('dblclick', { bubbles: true }));
		target.removeEventListener('dblclick', early);
		target.removeEventListener('dblclick', late);
		assert.deepEqual(logs, ['early', 'ondblclick', 'late']);
	}
});

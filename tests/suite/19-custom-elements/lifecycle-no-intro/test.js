import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-intro'],
	description: 'Creating the hosted instance does not run intro transitions of the initial content, even global ones; content created later runs its intros (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, raf, logs }) {
		const el = document.createElement('ce-t-no-intro');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		raf.tick(100);
		assert.deepEqual(logs, []);
		el.shadowRoot.querySelector('button').click();
		flushSync();
		raf.tick(200);
		assert.deepEqual(logs, ['intro span']);
		el.remove();
		await Promise.resolve();
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.managed.pointer-timing"],
	description: "A managed pointer listener that is removed before it was added never receives events",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs, window }) {
		await Promise.resolve();
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('pointerdown', { bubbles: true }));
		div.dispatchEvent(new window.Event('pointerup', { bubbles: true }));
		assert.deepEqual(logs, ['kept']);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.context-copy', 'api.hydrate.options'],
	description: 'The context Map given to hydrate is visible to the hydrated root instance and its descendants, and setContext in the root instance does not modify it (hydrate only: hydrates a copy of the server output with a context option)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const context = new Map([['given', 'G']]);
		const exports = hydrate(Self, { target: d, context });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>G</p> <span>G by-root given,added</span>');
		assert.deepEqual([...context.keys()], ['given']);
		await unmount(exports);
		d.remove();
	}
});

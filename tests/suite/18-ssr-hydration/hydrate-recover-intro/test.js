import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.recover-intro'],
	description: 'When hydration fails and hydrate mounts the component instead, intro transitions play only if the intro option of hydrate is true (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch', 'hydration_mismatch'],
	async test({ target, instance, assert, document, logs, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		assert.deepEqual(logs, []);
		const i = target.innerHTML.lastIndexOf('</p>') + '</p>'.length;
		const crafted = target.innerHTML.slice(0, i) + '<i>x</i>' + target.innerHTML.slice(i);
		for (const intro of [undefined, true]) {
			logs.length = 0;
			const d = document.createElement('div');
			d.innerHTML = crafted;
			document.body.appendChild(d);
			const exports = hydrate(Self, intro === undefined ? { target: d } : { target: d, intro });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>hi</p>');
			assert.deepEqual(logs, intro ? ['transition'] : []);
			await unmount(exports);
			d.remove();
		}
	}
});

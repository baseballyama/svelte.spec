import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-src-warning', 'hydrate.attribute.repair'],
	description: 'In development mode, a src attribute whose client value differs from the server value keeps the server value, and no hydration_attribute_changed is emitted when the element is covered by a svelte-ignore comment for that code (port of runtime-runes/hydration-attribute-changed-ignored; hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d, props: { browser: true } });
		flushSync();
		assert.equal(d.querySelector('img').getAttribute('src'), 'b.png');
		await unmount(exports);
		d.remove();
	}
});

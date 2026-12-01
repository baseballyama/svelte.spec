import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.mismatch.warning', 'hydrate.mismatch.trailing'],
	description: 'In development mode, a trailing node in the server output emits hydration_mismatch before hydrate recovers (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_mismatch'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		const i = target.innerHTML.lastIndexOf('</button>') + '</button>'.length;
		d.innerHTML = target.innerHTML.slice(0, i) + 'trailing text' + target.innerHTML.slice(i);
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>0</button>');
		await unmount(exports);
		d.remove();
	}
});

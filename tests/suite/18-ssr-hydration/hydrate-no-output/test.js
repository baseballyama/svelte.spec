import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.no-output'],
	description: 'hydrate on a target without a server output as children empties it and mounts the component, without a warning (hydrate only: tests crafted targets)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const cases = ['', '<p class="a">L</p> <button>0</button>', '<div>' + target.innerHTML + '</div>', 'some text'];
		for (const html of cases) {
			const d = document.createElement('div');
			d.innerHTML = html;
			document.body.appendChild(d);
			const old = [...d.childNodes];
			const exports = hydrate(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>0</button>');
			for (const n of old) assert.equal(n.parentNode, null);
			assert.equal(exports.hello(), 'hi L');
			d.querySelector('button').click();
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>1</button>');
			await unmount(exports);
			d.remove();
		}
		assert.deepEqual(warnings, []);
	}
});

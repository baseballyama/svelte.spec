import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.text.repair'],
	description: 'When an expression tag has another value on the client than in the server output, hydration sets the claimed text to the client value without a warning (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>a</p> <span>x a y</span> <button>a0</button>');
		const p = d.querySelector('p');
		const button = d.querySelector('button');
		const exports = hydrate(Self, { target: d, props: { value: 'client' } });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>client</p> <span>x client y</span> <button>client0</button>');
		assert.equal(d.querySelector('p'), p);
		assert.equal(d.querySelector('button'), button);
		button.click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>client</p> <span>x client y</span> <button>client1</button>');
		assert.deepEqual(warnings, []);
		await unmount(exports);
		d.remove();
	}
});

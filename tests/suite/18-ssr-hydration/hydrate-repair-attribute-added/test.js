import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: 'Hydration adds an attribute that the server did not render, removes a spread attribute whose client value is undefined, and sets the value and checked properties of inputs without bindings, without a warning (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { v: undefined },
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const div = d.querySelector('div');
		const [text, checkbox] = d.querySelectorAll('input');
		assert.equal(div.hasAttribute('class'), false);
		assert.equal(div.getAttribute('data-s'), '');
		assert.equal(text.value, '');
		assert.equal(checkbox.checked, false);
		const exports = hydrate(Self, { target: d, props: { v: 'bar' } });
		flushSync();
		assert.equal(d.querySelector('div'), div);
		const [text2, checkbox2] = d.querySelectorAll('input');
		assert.equal(text2, text);
		assert.equal(checkbox2, checkbox);
		assert.equal(div.getAttribute('class'), 'bar');
		assert.equal(div.hasAttribute('data-s'), false);
		assert.equal(text.value, 'bar');
		assert.equal(checkbox.checked, true);
		assert.deepEqual(warnings, []);
		await unmount(exports);
		d.remove();
	}
});

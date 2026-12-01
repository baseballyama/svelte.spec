import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: 'Dynamic attributes take their client value during hydration without a warning, except src, which keeps the server value with hydration_attribute_changed in development mode (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed'],
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const div = d.querySelector('div');
		const exports = hydrate(Self, { target: d, props: { value: 'b' } });
		flushSync();
		assert.equal(d.querySelector('div'), div);
		assert.equal(div.getAttribute('title'), 'b');
		assert.equal(div.getAttribute('class'), 'c-b');
		assert.equal(div.hasAttribute('data-x'), false);
		assert.equal(d.querySelector('img').getAttribute('src'), '/a.png');
		assert.deepEqual(warnings, ['hydration_attribute_changed']);
		await unmount(exports);
		d.remove();
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.warning', 'api.hydrate.mismatch-async'],
	description: 'When an element was inserted into server output that is hydrated after an await, the hydration mismatch is recovered from: the content is rendered once and is interactive (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeWarnings: ['hydration_mismatch'],

	async test({ assert, target, instance, document }) {
		const { hydrate, unmount, tick, Self } = instance.api;
		const html = target.innerHTML;
		await tick();
		await tick();
		const d = document.createElement('div');
		d.innerHTML = html;
		d.querySelector('input').after(document.createElement('extension-control'));
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d });
		await tick();
		await tick();
		d.querySelector('button').click();
		await tick();
		assert.equal(d.querySelectorAll('button').length, 1);
		assert.equal(d.querySelector('button').textContent, '1');
		await unmount(exports);
		d.remove();
	}
});

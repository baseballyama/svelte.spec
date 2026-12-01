import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: 'The props and context options of hydrate are those of mount (hydrate only: tests hydrate options)',
	kind: 'runtime',
	modes: ['hydrate'],
	props: { label: 'P' },
	html: '<p>P none</p>',
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const exports = hydrate(Self, { target: d, props: { label: 'P' }, context: new Map([['c', 'ctx']]) });
		flushSync();
		assert.equal(d.querySelector('p'), p);
		assert.htmlEqual(d.innerHTML, '<p>P ctx</p>');
		assert.deepEqual(warnings, []);
		await unmount(exports);
		d.remove();
	}
});

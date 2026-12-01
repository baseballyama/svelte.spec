import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.effects'],
	description: 'After hydration, actions, attachments, effects and onMount run at the next flush, not during hydrate, with the adopted elements (hydrate only: tests hydration)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>x</p>',
	async test({ target, assert, logs, instance, document }) {
		assert.deepEqual(logs, ['script', 'action P', 'attach P', 'effect true', 'mount']);
		assert.equal(instance.api.getP(), target.querySelector('p'));

		const { hydrate, unmount, flushSync, Self } = instance.api;
		logs.length = 0;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const exports = hydrate(Self, { target: d });
		assert.deepEqual(logs, ['script']);
		flushSync();
		assert.deepEqual(logs, ['script', 'action P', 'attach P', 'effect true', 'mount']);
		assert.equal(exports.api.getP(), p);
		await unmount(exports);
		d.remove();
	}
});

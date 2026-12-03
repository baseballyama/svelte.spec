import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.effects'],
	description: 'After hydration, actions, attachments, effects and onMount run at the next flush, not during hydrate, with the adopted elements: the action, the attachment and bind:this receive the element that was in the target before hydrate, compared by identity (hydrate only: tests hydration)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>x</p>',
	async test({ target, assert, logs, instance, document }) {
		// the harness hydration: the p that the action and the attachment received is not known to the test before it
		assert.deepEqual(logs, ['script', 'action false', 'attach false', 'effect true', 'mount']);
		assert.ok(instance.api.getP() === target.querySelector('p'));

		const { hydrate, unmount, flushSync, Self } = instance.api;
		logs.length = 0;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		// the action and the attachment log whether they received this element, the one present before hydrate
		globalThis.__ssr18_adopted = p;
		try {
			const exports = hydrate(Self, { target: d });
			assert.deepEqual(logs, ['script']);
			flushSync();
			assert.deepEqual(logs, ['script', 'action true', 'attach true', 'effect true', 'mount']);
			assert.ok(exports.api.getP() === p);
			assert.ok(d.querySelector('p') === p);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_adopted;
			d.remove();
		}
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync', 'derived.override.stale', 'ce.reflect.update'],
	description: 'Setting a declared prop right after removing its observed attribute, with no read in between, sets the prop synchronously, and the reflect effect writes the attribute back at the next flush (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-set-after-removed');
		el.setAttribute('flag', '');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.equal(el.getAttribute('flag'), '');
		el.removeAttribute('flag');
		el.flag = true;
		assert.equal(el.flag, true);
		flushSync();
		assert.equal(el.getAttribute('flag'), '');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p>');
		el.remove();
	}
});

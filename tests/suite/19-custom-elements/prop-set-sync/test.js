import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync'],
	description: 'Setting the property of a declared prop while the instance exists updates the DOM and runs effects synchronously; undefined selects the fallback (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const el = document.createElement('ce-t-prop-set-sync');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.deepEqual(logs, ['effect fallback']);
		el.name = 'a';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a</p>');
		assert.deepEqual(logs, ['effect fallback', 'effect a']);
		el.name = undefined;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>fallback</p>');
		assert.equal(el.name, 'fallback');
		el.remove();
	}
});

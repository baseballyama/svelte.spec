import { defineTest } from '#harness';

export default defineTest({
	spec: [
		'ce.lifecycle.deferred',
		'ce.lifecycle.attributes',
		'ce.lifecycle.no-flush',
		'ce.attr.change',
		'ce.reflect.initial',
		'ce.prop.set-sync',
		'ce.slot.native',
		'ce.lifecycle.destroy'
	],
	description: 'In development mode a host goes through the same lifecycle: deferred creation, attributes as props, effects at the next flush, attribute and property updates, reflection, native slots and destruction (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, dev: true },

	async test({ assert, logs, flushSync }) {
		const el = document.createElement('ce-t-lifecycle-dev');
		el.setAttribute('name', 'a');
		document.body.append(el);
		assert.equal(el.shadowRoot.innerHTML, '');
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a false</p><slot></slot>');
		assert.equal(el.hasAttribute('flag'), false);
		assert.deepEqual(logs, []);
		flushSync();
		assert.deepEqual(logs, ['effect a']);
		el.setAttribute('name', 'b');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a false</p><slot></slot>');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b false</p><slot></slot>');
		el.flag = 1;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b true</p><slot></slot>');
		assert.equal(el.getAttribute('flag'), '');
		el.remove();
		await Promise.resolve();
		assert.equal(el.shadowRoot.innerHTML, '');
		assert.deepEqual(logs, ['effect a', 'teardown a', 'effect b', 'teardown b']);
	}
});

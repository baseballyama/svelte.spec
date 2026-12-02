import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.regular-instance', 'ce.compile.accessors', 'ce.compile.css-injected', 'ce.prop.get'],
	description: 'Ported from custom-elements-samples/nested: a custom element component used as a child component of a hosted instance behaves as an ordinary component (slots in place, context, bindings), has accessors, and its styles go to the shadow root of the host (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-nested-app></ce-t-nested-app>';
		await Promise.resolve();
		await Promise.resolve();
		const el = host.firstChild;
		const root = el.shadowRoot;
		const button = root.querySelector('button');
		assert.equal(el.counter.count, 0);
		assert.equal(button.innerHTML, 'count: 0');
		assert.equal(root.querySelector('span').innerHTML, 'slot 0');
		assert.equal(root.querySelector('p').innerHTML, 'Context works');
		assert.equal(root.querySelectorAll('slot').length, 0);
		assert.equal(getComputedStyle(button).color, 'rgb(255, 0, 0)');
		button.click();
		flushSync();
		assert.equal(el.counter.count, 1);
		assert.equal(el.count, 1);
		assert.equal(button.innerHTML, 'count: 1');
		assert.equal(root.querySelector('span').innerHTML, 'slot 1');
		host.remove();
	}
});

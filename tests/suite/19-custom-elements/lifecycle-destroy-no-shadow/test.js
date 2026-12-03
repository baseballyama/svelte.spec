import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.destroy', 'ce.lifecycle.reconnect', 'ce.lifecycle.target', 'ce.class.shadow-none'],
	description: 'With shadow: "none", destroying the instance removes only its own nodes and keeps the light-DOM children of the element; connecting again appends one new instance after them (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-destroy-no-shadow name="n"><span>light</span></ce-t-destroy-no-shadow>';
		const el = host.firstChild;
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.innerHTML, '<span>light</span><p>n</p>');
		el.remove();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.innerHTML, '<span>light</span>');
		host.append(el);
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.innerHTML, '<span>light</span><p>n</p>');
		assert.deepEqual(logs, ['init n', 'destroy n', 'init n']);
		host.remove();
	}
});

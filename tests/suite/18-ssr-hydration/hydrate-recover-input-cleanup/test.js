import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover'],
	description: 'The target has a text node where the server output has an input, and a node after the content: hydrate mounts the component instead, and the flush after it does not throw (expected failure; hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		const i = target.innerHTML.lastIndexOf('</button>') + '</button>'.length;
		const html = target.innerHTML.slice(0, i) + '<hr>' + target.innerHTML.slice(i);
		d.innerHTML = html.replace(/<input[^>]*>/, 'text');
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d });
		assert.doesNotThrow(() => flushSync());
		assert.equal(d.querySelector('input').value, 'a');
		d.querySelector('button').click();
		flushSync();
		assert.equal(d.querySelector('input').value, 'ab');
		assert.equal(d.querySelector('p').textContent, 'ab');
		await unmount(exports);
		d.remove();
	}
});

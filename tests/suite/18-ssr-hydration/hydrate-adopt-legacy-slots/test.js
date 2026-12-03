import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydrate.adopt', 'api.hydrate.returns'],
	description: 'hydrate of a legacy-mode component adopts an element bound with bind:this, which the exports object then holds, and the content of named and default slots and of slot fallback text (ports of hydration/element-ref and text-fallback; hydrate only: hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<h1>Hello world!</h1> <div><div slot="foo">foo override</div> default bar fallback</div>',
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const before = d.innerHTML;
		const elements = [...d.querySelectorAll('*')];
		const h1 = d.querySelector('h1');
		const texts = [...d.querySelectorAll('div')[0].childNodes].filter((n) => n.nodeType === 3 && n.data.trim());
		assert.deepEqual(texts.map((t) => t.data.trim()), ['default', 'bar fallback']);
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, before);
		sameNodes(assert, [...d.querySelectorAll('*')], elements);
		assert.ok(exports.h1 === h1, 'bind:this holds the adopted h1');
		for (const t of texts) assert.ok(t.isConnected, t.data);
		await unmount(exports);
		d.remove();
	}
});

import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydrate.adopt', 'api.hydrate.interactive'],
	description: 'In development mode, hydrate adopts every element and the top-level text node of a server output made of if, each and key blocks, a rendered snippet, a child component with children, svelte:element and {@html}; after hydration, state changes update the adopted DOM and create new nodes only where the content changes (ports of hydration/top-level-text, standalone-component, claim-static, if-block, each-block, component; hydrate only: hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const expected = 'Text at the top <button>go</button> <p>shown</p> <ul><li>1</li><li>2</li></ul> <b>2</b> <section><i>slotted</i></section> <article>dynamic</article> <span>raw</span>';
		assert.htmlEqual(d.innerHTML, expected);
		const elements = [...d.querySelectorAll('*')];
		const text = [...d.childNodes].find((n) => n.nodeType === 3 && n.data.includes('Text at the top'));
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, expected);
		sameNodes(assert, [...d.querySelectorAll('*')], elements);
		assert.ok(text.isConnected);
		assert.equal(text.parentNode, d);

		const [li1, li2] = d.querySelectorAll('li');
		const section = d.querySelector('section');
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.innerHTML, 'Text at the top <button>go</button> <p>hidden</p> <ul><li>1</li><li>2</li><li>3</li></ul> <b>3</b> <section><i>slotted</i></section> <aside>dynamic</aside> <span>raw</span>');
		const lis = d.querySelectorAll('li');
		assert.equal(lis[0], li1);
		assert.equal(lis[1], li2);
		assert.equal(d.querySelector('section'), section);
		await unmount(exports);
		assert.equal(text.isConnected, false);
		d.remove();
	}
});

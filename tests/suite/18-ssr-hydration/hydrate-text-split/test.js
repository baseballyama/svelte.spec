import { defineTest } from '#harness';

const LARGE = 'x'.repeat(70000);

/** the Text children of an element */
const texts = (el) => [...el.childNodes].filter((n) => n.nodeType === 3);

export default defineTest({
	spec: ['hydrate.text.split'],
	description: 'When the server-rendered text of an expression tag (the only child of an element, the first child before an element, a child after an element, and the content of an if block) is split into several consecutive Text nodes (as browsers do when parsing a text longer than 65536 characters; here split with splitText), hydration claims it as one text: each element ends with a single Text node holding the whole text, and a later change of the value replaces the whole text (port of runtime-browser/hydrate-large-text-node; hydrate only: hydrates a split copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const ids = ['only', 'first', 'after', 'block'];
		
		for (const id of ids) {
			const el = d.querySelector('#' + id);
			const [t] = texts(el);
			assert.equal(t.data, LARGE);
			// the first node keeps 65536 characters, as in browsers
			t.splitText(65536).splitText(2000);
			assert.equal(texts(el).length, 3, id);
		}
		const exports = hydrate(Self, { target: d });
		flushSync();
		for (const id of ids) {
			const el = d.querySelector('#' + id);
			assert.equal(texts(el).length, 1, id);
			assert.equal(texts(el)[0].data, LARGE, id);
		}
		exports.set('short');
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p id="only">short</p> <p id="first">short<b>b</b></p> <p id="after"><b>b</b>short</p> <div id="block">short</div>');
		for (const id of ids) assert.equal(texts(d.querySelector('#' + id)).length, 1, id);
		await unmount(exports);
		d.remove();
	}
});

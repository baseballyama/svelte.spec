import { defineTest } from '#harness';

const FULL = `start ${'x'.repeat(70000)} end`;

/** the Text children of an element */
const texts = (el) => [...el.childNodes].filter((n) => n.nodeType === 3);

export default defineTest({
	spec: ['hydrate.text.split'],
	description: 'When the server-rendered text of static text combined with an expression tag is split into several consecutive Text nodes (as browsers do when parsing a text longer than 65536 characters; here split with splitText), hydration claims it as one text, without a hydration mismatch: the element ends with a single Text node, and a later change replaces the whole text (hydrate only: hydrates a split copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const [t] = texts(p);
		assert.equal(t.data, FULL);
		// the first node keeps 65536 characters, as in browsers
		t.splitText(65536);
		assert.equal(texts(p).length, 2);
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.ok(d.querySelector('p') === p, 'the p element is adopted');
		assert.equal(texts(p).length, 1);
		assert.equal(texts(p)[0].data, FULL);
		exports.set('short');
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>start short end</p>');
		assert.equal(texts(p).length, 1);
		await unmount(exports);
		d.remove();
	}
});

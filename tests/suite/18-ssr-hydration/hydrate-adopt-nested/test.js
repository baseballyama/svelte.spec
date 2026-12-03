import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydrate.adopt'],
	description: 'hydrate adopts nested elements, siblings of an if block inside an element, the text of an expression tag followed by static text and an element, a child component inside an element, children rendered at the top level of a child component, and snippets rendered inside if and each blocks, creating no second copy (ports of hydration/claim-text, element-nested, element-nested-sibling, expression-sibling, component-in-element, standalone-snippet; hydrate only: hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: `
		<p>This <code>p</code> and the children below are direct children of the root.</p>
		<main>There should be one</main>
		<div class="outer"><p class="inner">nested</p></div>
		<p class="sib"><span>1</span> <code>2</code></p>
		<p class="expr">1 2 <span>3</span></p>
		<div class="host"><p class="nested">nested</p></div>
		<em>thing</em> <em>thing</em><em>thing</em><em>thing</em>
	`,
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const before = d.innerHTML;
		const elements = [...d.querySelectorAll('*')];
		const text = d.querySelector('.expr').firstChild;
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, before);
		sameNodes(assert, [...d.querySelectorAll('*')], elements);
		assert.equal(d.querySelectorAll('main').length, 1);
		assert.equal(d.querySelector('.expr').firstChild, text);
		assert.ok(text.data.startsWith('1'));
		await unmount(exports);
		assert.equal(text.isConnected, false);
		d.remove();
	}
});

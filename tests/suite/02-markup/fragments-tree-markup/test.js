import { defineTest } from '#harness';

const NS = { 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' };

export default defineTest({
	spec: ['markup.element.create', 'markup.element.lowercase', 'attr.runtime.static', 'text.charref.named', 'markup.whitespace.pre-newline', 'markup.whitespace.removable', 'html.template.content', 'ns.foreign-object', 'ns.children-svg', 'ns.children-mathml', 'markup.element.noscript'],
	description: 'With the compile option fragments: "tree", the client creates the same DOM for static markup: element and attribute names, decoded text and attribute values, white space, the leading line feed of pre and textarea, template contents, namespaces and an empty noscript',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { fragments: 'tree' },
	test: ({ target, assert, mode }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		assert.deepEqual([...div.attributes].map((a) => a.name).sort(), ['class', 'data-x', 'hidden', 'title']);
		assert.equal(div.getAttribute('title'), '&<"');
		assert.equal(div.textContent, 't & <x> ©  |');
		const input = /** @type {HTMLInputElement} */ (target.querySelector('input'));
		assert.equal(input.disabled, true);
		assert.equal(input.defaultValue, 'v');
		assert.equal(target.querySelector('pre')?.textContent, 'x\n y');
		assert.equal(target.querySelector('textarea')?.value, 't');
		const template = /** @type {HTMLTemplateElement} */ (target.querySelector('template'));
		assert.equal(template.childNodes.length, 0);
		assert.equal(template.content.querySelector('p')?.textContent, 'in template');
		const ns = (/** @type {Element} */ el) => el.localName + ':' + NS[/** @type {keyof NS} */ (el.namespaceURI)];
		assert.deepEqual([...target.querySelectorAll('svg, svg *, math, math *')].map(ns), ['svg:svg', 'foreignObject:svg', 'p:html', 'a:svg', 'circle:svg', 'clipPath:svg', 'math:mathml', 'mi:mathml']);
		assert.equal(target.querySelector('svg')?.getAttribute('viewBox'), '0 0 1 1');
		assert.deepEqual([...(/** @type {HTMLElement} */ (target.querySelector('ul'))).childNodes].map((n) => n.nodeName), ['LI', '#text', 'LI']);
		assert.deepEqual([...(/** @type {HTMLElement} */ (target.querySelector('tr'))).childNodes].map((n) => n.nodeName), ['TD']);
		const noscript = /** @type {HTMLElement} */ (target.querySelector('noscript'));
		if (mode === 'client') assert.equal(noscript.childNodes.length, 0);
	}
});

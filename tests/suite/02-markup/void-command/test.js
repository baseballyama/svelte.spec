import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.void.command', 'markup.void.no-content'],
	description: 'command is a void element name: the nodes after its start tag are rendered and updated; whether the DOM makes them siblings or children of the command element is implementation-defined, so only their presence and content are checked',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		assert.equal(div.querySelectorAll('command').length, 1);
		const span = /** @type {HTMLSpanElement} */ (div.querySelector('span'));
		assert.equal(span.textContent, '0');
		assert.ok(span.compareDocumentPosition(/** @type {Element} */ (div.querySelector('command'))) & 2, 'span follows command');
		div.querySelector('button')?.click();
		flushSync();
		assert.equal(div.querySelectorAll('span').length, 1);
		assert.equal(div.querySelector('span')?.textContent, '1');
	},
	testServer: ({ html, assert }) => {
		const t = document.createElement('template');
		t.innerHTML = html;
		const div = /** @type {HTMLDivElement} */ (t.content.querySelector('div'));
		assert.equal(div.querySelectorAll('command').length, 1);
		assert.equal(div.querySelector('span')?.textContent, '0');
		assert.equal(div.querySelectorAll('button').length, 1);
		assert.ok(!/<\/command>/i.test(html), 'no end tag for a void element');
	}
});

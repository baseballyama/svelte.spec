import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.foreign-breakout.render', 'ns.foreign-breakout'],
	description:
		'An element whose start tag ends foreign content (b inside an SVG g element) is rendered and updated; its namespace and its place in the DOM are implementation-defined, so only its text is checked',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const b = () => [...target.querySelectorAll('*')].filter((el) => el.localName === 'b');
		assert.equal(b().length, 1);
		assert.equal(b()[0].textContent, '0');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(b().length, 1);
		assert.equal(b()[0].textContent, '1');
	},
	testServer({ html, assert }) {
		const t = document.createElement('template');
		t.innerHTML = html;
		const b = [...t.content.querySelectorAll('*')].filter((el) => el.localName === 'b');
		assert.equal(b.length, 1);
		assert.equal(b[0].textContent, '0');
	}
});

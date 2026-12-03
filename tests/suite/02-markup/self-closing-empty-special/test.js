import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.self-closing.empty'],
	description: 'Whatever its name, a self-closing element is empty: the raw text elements script and style, textarea, and the elements whose end tag may be omitted (p, li, dt, dd, rt, rp, optgroup, option, thead, #t tbody, tfoot, tr, td, th); what follows is a sibling',
	kind: 'runtime',
	html: `<div>
		<div id="raw"><script></script>a<style></style>b<textarea></textarea>c<p></p>d</div>
		<ul><li></li><li>e</li></ul>
		<dl><dt></dt><dd></dd><dt>f</dt></dl>
		<ruby>g<rp></rp><rt></rt></ruby>
		<select><optgroup></optgroup><option></option><option>h</option></select>
		<table id="t"><thead></thead><tbody></tbody><tfoot></tfoot></table>
		<table><tbody><tr></tr><tr><td></td><th></th><td>i</td></tr></tbody></table>
	</div>`,
	test: ({ target, assert }) => {
		const raw = /** @type {HTMLElement} */ (target.querySelector('#raw'));
		assert.deepEqual([...raw.childNodes].map((n) => n.nodeName), ['SCRIPT', '#text', 'STYLE', '#text', 'TEXTAREA', '#text', 'P', '#text']);
		assert.equal(/** @type {HTMLTextAreaElement} */ (raw.querySelector('textarea')).value, '');
		for (const el of target.querySelectorAll('script, style, p, li:first-child, dd, rt, rp, optgroup, option:first-of-type, thead, #t tbody, tfoot, tr:first-child, td:first-child, th')) {
			assert.equal(el.childNodes.length, 0, el.localName);
		}
	}
});

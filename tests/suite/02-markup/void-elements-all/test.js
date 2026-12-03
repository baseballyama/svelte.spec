import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.void.no-content', 'markup.element.server'],
	description: 'Every void element name (other than command, see void-command) has no content and no end tag: the nodes after its start tag are its siblings, on the client and in server output',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div><area>a<base>b<br>c<embed>d<hr>e<img alt="">f<input>g<keygen>h<link>i<meta>j<param>k<source>l<track>m<wbr>0<button>b</button></div><table><colgroup><col><col></colgroup></table>',
	test: ({ target, assert, flushSync }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		for (const el of div.children) assert.equal(el.childNodes.length, el.localName === 'button' ? 1 : 0, el.localName);
		assert.equal(target.querySelectorAll('col').length, 2);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(div.lastElementChild?.previousSibling?.textContent, '1');
	}
});

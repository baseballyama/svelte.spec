import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.surrounding'],
	description: 'Nodes of the target before and after the server output, including a comment that is not a hydration marker, are kept by hydration (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = '<span>before</span>text<!-- unrelated -->\n  ' + target.innerHTML + '<span>after</span>';
		document.body.appendChild(d);
		const [before, after] = d.querySelectorAll('span');
		const p = d.querySelector('p');
		const comment = [...d.childNodes].find((n) => n.nodeType === 8 && n.data === ' unrelated ');
		assert.ok(comment);
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.deepEqual(warnings, []);
		assert.equal(d.querySelector('p'), p);
		assert.equal(d.firstChild, before);
		assert.equal(d.lastChild, after);
		assert.equal(comment.parentNode, d);
		assert.equal(comment.previousSibling.nodeValue, 'text');
		assert.htmlEqual(d.innerHTML, '<span>before</span>text <p class="a">L</p> <button>0</button><span>after</span>');
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<span>before</span>text <p class="a">L</p> <button>1</button><span>after</span>');
		await unmount(exports);
		d.remove();
	}
});

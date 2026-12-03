import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.surrounding'],
	description: 'Nodes of the target before and after the server output, including text before it and a comment that is not a hydration marker after it, are kept by hydration (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		// the comment follows the server output: a comment before it could be taken for the start marker of the root, which is implementation-defined (NOTE of sec-hydration-markers)
		d.innerHTML = '<span>before</span>text\n  ' + target.innerHTML + '<!-- unrelated --><span>after</span>';
		document.body.appendChild(d);
		const [before, after] = d.querySelectorAll('span');
		const p = d.querySelector('p');
		const comment = [...d.childNodes].find((n) => n.nodeType === 8 && n.data === ' unrelated ');
		assert.ok(comment);
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.equal(d.querySelector('p'), p);
		assert.equal(d.firstChild, before);
		assert.equal(d.lastChild, after);
		assert.equal(comment.parentNode, d);
		assert.ok(comment.nextSibling === after);
		assert.ok(before.nextSibling.nodeType === 3 && before.nextSibling.data.startsWith('text'));
		assert.htmlEqual(d.innerHTML, '<span>before</span>text <p class="a">L</p> <button>0</button><span>after</span>');
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<span>before</span>text <p class="a">L</p> <button>1</button><span>after</span>');
		await unmount(exports);
		d.remove();
	}
});

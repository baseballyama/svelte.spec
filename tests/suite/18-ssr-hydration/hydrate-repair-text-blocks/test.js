import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['hydrate.text.repair'],
	description: 'Hydration sets the client value of expression tags inside if, each and key blocks, child components and rendered snippets, for non-ASCII strings and for numbers, keeping the claimed elements and without a warning (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const before = [...d.querySelectorAll('*')];
		assert.htmlEqual(d.innerHTML, '<p>if s</p><i>x-s</i><i>y-s</i><b>s</b><em>s</em><u>s</u><span>1</span>');
		const props = { v: 'ü日本', n: 1.5, items: ['x', 'y'] };
		const exports = hydrate(Self, { target: d, props });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>if ü日本</p><i>x-ü日本</i><i>y-ü日本</i><b>ü日本</b><em>ü日本</em><u>ü日本</u><span>1.5</span>');
		sameNodes(assert, [...d.querySelectorAll('*')], before);
		await unmount(exports);
		d.remove();
	}
});

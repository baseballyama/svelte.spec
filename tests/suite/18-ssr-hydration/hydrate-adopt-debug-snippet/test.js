import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydrate.adopt', 'api.hydrate.interactive'],
	description: 'A debug tag and a snippet declaration (with a whitespace body) before an element inside an element produce no nodes that would shift the claimed nodes: in hydrate mode, hydrating a copy of the server output adopts every element (compared by identity with the elements present before the call) and the instance stays interactive; client and server modes check the output (ports of hydration/no-reset-debug and no-reset-snippet; production mode, where the debug tag does not log)',
	kind: 'runtime',
	html: '<div><span>something</span></div> <div><span>other</span></div> <button>42</button>',
	async test({ target, assert, flushSync, mode, instance, document }) {
		let root = target;
		/** @type {any} */
		let exports;
		if (mode === 'hydrate') {
			const { hydrate, Self } = instance.api;
			root = document.createElement('div');
			root.innerHTML = target.innerHTML;
			document.body.appendChild(root);
			const elements = [...root.querySelectorAll('*')];
			exports = hydrate(Self, { target: root });
			flushSync();
			sameNodes(assert, [...root.querySelectorAll('*')], elements);
		}
		const spans = [...root.querySelectorAll('span')];
		const button = root.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(root.innerHTML, '<div><span>something</span></div> <div><span>other</span></div> <button>43</button>');
		sameNodes(assert, [...root.querySelectorAll('span')], spans);
		assert.ok(root.querySelector('button') === button);
		if (exports) {
			await instance.api.unmount(exports);
			root.remove();
		}
	}
});

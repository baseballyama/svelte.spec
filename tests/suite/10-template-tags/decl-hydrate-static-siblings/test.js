import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt', 'decl.evaluate-once'],
	description: 'A declaration tag among static text and elements of an element does not disturb hydration: the server-rendered elements are adopted and the initializer is evaluated once (hydrate only: the test hydrates a copy of the server output and compares the elements by identity)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>x<b>y</b></p><button>1</button>',

	async test({ target, instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const root = document.createElement('div');
		root.innerHTML = target.innerHTML;
		document.body.appendChild(root);
		const elements = [...root.querySelectorAll('*')];
		logs.length = 0;
		const exports = hydrate(Self, { target: root });
		try {
			flushSync();
			assert.deepEqual(logs, ['init']);
			const now = [...root.querySelectorAll('*')];
			assert.equal(now.length, elements.length);
			now.forEach((e, i) => assert.ok(e === elements[i], `element ${i} (${e.localName}) was replaced`));
			root.querySelector('button').click();
			flushSync();
			assert.htmlEqual(root.innerHTML, '<p>x<b>y</b></p><button>2</button>');
		} finally {
			await unmount(exports);
			root.remove();
		}
	}
});

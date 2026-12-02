import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.hydrate', 'svelte-element.tag-change'],
	description: 'Hydration claims the server-rendered element of a svelte:element and its content (custom elements in it are connected once); a later tag change recreates the element',
	kind: 'runtime',
	html: '<div id="parent"><spec16-probe id="child"></spec16-probe></div><spec16-probe id="custom"></spec16-probe><button>change</button>',
	test({ target, flushSync, assert }) {
		const connections = globalThis.__spec16_connections;
		try {
			assert.deepEqual(connections, { child: 1, custom: 1 });
			target.querySelector('button').click();
			flushSync();
			assert.equal(target.querySelector('#parent').localName, 'section');
			assert.equal(target.querySelector('#custom').localName, 'aside');
			assert.deepEqual(connections, { child: 2, custom: 1 });
		} finally {
			globalThis.__spec16_connections = {};
		}
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.other-document'],
	description: 'mount into the body of a document created by createHTMLDocument renders the component there, with its nodes in that document; event handlers and state updates (including a block and a child component) work, and unmount removes the content (port of runtime-browser/mount-in-iframe without its CSS part, which is css.injected.other-document; client only: tests mount)',
	kind: 'runtime',
	modes: ['client'],
	async test({ module, assert, document }) {
		const { mount, unmount, flushSync, Counter } = module;
		// an iframe document cannot be created in the harness (jsdom fails to create the window of a frame under the fake clock)
		const doc = document.implementation.createHTMLDocument('other');
		const target = doc.body;
		const instance = mount(Counter, { target, props: { start: 0 } });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>count: 0</button> <h1>inner 0</h1>');
		const button = target.querySelector('button');
		const h1 = target.querySelector('h1');
		assert.ok(button.ownerDocument === doc);
		assert.ok(h1.ownerDocument === doc);
		assert.equal(document.querySelector('button'), null, 'nothing is rendered into the global document');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>count: 1</button> <p>positive</p> <h1>inner 1</h1>');
		assert.ok(target.querySelector('button') === button);
		assert.ok(target.querySelector('h1') === h1);
		assert.ok(target.querySelector('p').ownerDocument === doc);
		await unmount(instance);
		assert.htmlEqual(target.innerHTML, '');
	}
});

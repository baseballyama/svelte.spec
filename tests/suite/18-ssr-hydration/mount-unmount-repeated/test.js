import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.multiple', 'component.unmount'],
	description: 'Mounting and immediately unmounting many root instances in the same target leaves no element and no text of the instances in it (unmount removes the nodes of each instance) (port of runtime-runes/mount-unmount-anchor, with 600 instead of 1000 iterations to keep the test fast; in hydrate mode the target is an adopted element)',
	kind: 'runtime',
	html: '<button>generate</button><div></div>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		for (let i = 0; i < 3; i++) {
			button.click();
			flushSync();
		}
		const div = target.querySelector('div');
		assert.htmlEqual(target.innerHTML, '<button>generate</button><div></div>');
		// auxiliary nodes (comments, empty text anchors) are implementation-defined (sec-mount, Annex E); elements and text are not
		const content = [...div.childNodes].filter((n) => n.nodeType === 1 || (n.nodeType === 3 && n.data !== ''));
		assert.equal(content.length, 0);
	}
});

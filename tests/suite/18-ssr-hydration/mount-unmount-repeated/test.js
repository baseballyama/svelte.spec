import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.multiple'],
	description: 'Mounting and immediately unmounting many root instances in the same target leaves no node in it (port of runtime-runes/mount-unmount-anchor; client only: the instances are mounted by an event handler)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>generate</button><div></div>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		for (let i = 0; i < 3; i++) {
			button.click();
			flushSync();
		}
		const div = target.querySelector('div');
		assert.htmlEqual(target.innerHTML, '<button>generate</button><div></div>');
		assert.equal(div.childNodes.length, 0);
	}
});

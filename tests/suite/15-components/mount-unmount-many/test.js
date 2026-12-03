import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.no-residue', 'component.unmount'],
	description: 'Each unmount removes every node that its mount inserted into the target, including auxiliary nodes, so repeated mount and unmount leave the target without child nodes (ported from runtime-runes/mount-unmount-anchor; no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>generate</button><div></div>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>generate</button><div></div>');
		assert.equal(target.querySelector('div').childNodes.length, 0);
	}
});

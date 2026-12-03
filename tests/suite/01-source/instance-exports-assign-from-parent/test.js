import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-assign-state', 'source.interface.instance-export-value'],
	description: 'Assigning an exported $state through the instance exports object (from a parent via bind:this) updates the child and the parent (server rendering has no instance)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0 0</p><button>0 / 0</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 2</p><button>1 / 2</button>');
	}
});

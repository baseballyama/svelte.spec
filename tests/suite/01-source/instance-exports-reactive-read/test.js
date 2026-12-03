import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-value'],
	description: 'Reading an exported state or derived through the instance exports object in a reactive context creates a dependency (server rendering has no instance)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0 0</p><button>0 / 0</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 2</p><button>1 / 2</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2 4</p><button>2 / 4</button>');
	}
});

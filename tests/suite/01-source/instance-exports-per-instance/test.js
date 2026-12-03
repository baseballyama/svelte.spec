import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-functions', 'source.instance-script.per-instance'],
	description: 'Calling an exported function calls the function declared in that instance, not in another instance of the same component',
	kind: 'runtime',
	html: '<p>0</p><p>0</p><button>a</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>0</p><button>a</button>');
	}
});

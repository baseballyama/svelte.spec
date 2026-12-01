import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.teardown-view'],
	description: 'Teardowns that run when content is destroyed after its outro see the sources written by the batch that removed it with their earlier values, and other sources with their current values',
	kind: 'runtime',
	html: '<button>hide</button><button>change</button><div><span>child</span></div>',

	test({ target, assert, flushSync, raf, logs }) {
		const [hide, change] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		raf.tick(50);
		change.click();
		flushSync();
		assert.deepEqual(logs, []);
		raf.tick(150);
		assert.deepEqual(logs, [['teardown', true, 1]]);
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>change</button>');
	}
});

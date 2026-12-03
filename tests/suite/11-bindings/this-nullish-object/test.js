import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.nullish-object'],
	description: 'When an intermediate object of the bind:this member chain has become undefined before the element is destroyed (in an earlier batch), destroying the element reads the chain as undefined and neither throws nor assigns: the object that held the element before keeps it',
	kind: 'runtime',
	ssrHtml: '<div></div><button>clear</button><button>hide</button><button>log</button>',

	test({ target, assert, flushSync, logs }) {
		const [clear, hide, log] = target.querySelectorAll('button');
		clear.click();
		flushSync();
		hide.click();
		flushSync();
		assert.equal(target.querySelectorAll('div').length, 0);
		log.click();
		assert.deepEqual(logs, [['undefined', 'DIV']]);
	}
});

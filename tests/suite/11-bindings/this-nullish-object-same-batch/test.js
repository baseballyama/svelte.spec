import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy'],
	description: 'When an intermediate object of the bind:this member chain becomes undefined in the batch that destroys the element, the destroy step reads the chain with the values from before that batch: it does not throw and assigns null to the property of the previous object',
	kind: 'runtime',
	ssrHtml: '<div></div><button>hide</button><button>log</button>',

	test({ target, assert, flushSync, logs }) {
		const [hide, log] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.equal(target.querySelectorAll('div').length, 0);
		log.click();
		assert.deepEqual(logs, [['undefined', null]]);
	}
});

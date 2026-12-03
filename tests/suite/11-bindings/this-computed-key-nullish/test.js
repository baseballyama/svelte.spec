import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy', 'bind.this.element'],
	description: 'When the variable used in a computed key of a bind:this expression becomes undefined in the batch that destroys the element, the destroy step reads the binding expression with the values from before that batch, so it does not throw, assigns null at the previous key and creates no other key (from the Svelte test bind-this-destroy-timing2)',
	kind: 'runtime',

	async test({ target, assert, flushSync, tick, logs }) {
		const [clear, log] = target.querySelectorAll('button');
		log.click();
		clear.click();
		await tick();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><button>log</button>');
		assert.deepEqual(logs[0], ['HELLO', 'SPAN']);
		log.click();
		assert.deepEqual(logs[1], ['HELLO', null]);
		assert.equal(logs.length, 2);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.nullish-object', 'bind.this.element'],
	description: 'When the object of a call in the binding expression of bind:this becomes undefined, reading the bound value on destroy yields undefined instead of throwing (from the Svelte test bind-this-destroy-timing2)',
	kind: 'runtime',

	async test({ target, assert, flushSync, tick, logs }) {
		const [clear, log] = target.querySelectorAll('button');
		log.click();
		clear.click();
		await tick();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><button>log</button>');
		assert.deepEqual(logs[0], ['HELLO', 'SPAN']);
	}
});

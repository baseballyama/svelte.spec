import { defineTest } from '#harness';

export default defineTest({
	spec: ['tick.applies-pending', 'batch.cascade', 'batch.inv.flush-completeness'],
	description: 'tick() resolves only after the effects that the pending changes caused, and those that their writes caused in turn, have run (ported from the svelte sample tick-timing)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, tick }) {
		const button = target.querySelector('button');
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>5</button>');
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>6</button>');
	}
});

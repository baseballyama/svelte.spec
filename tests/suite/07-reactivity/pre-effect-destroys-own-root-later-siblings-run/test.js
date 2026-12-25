import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.effect.order-update'],
	description: 'When a pre effect destroys the effect root that contains it during a flush, the flush goes on with the effects after that root (client and hydrate: effects do not run again on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		logs.length = 0;
		button.click();
		flushSync();
		assert.deepEqual(logs, ['inner 1', 'pre 1', 'user 1']);
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});

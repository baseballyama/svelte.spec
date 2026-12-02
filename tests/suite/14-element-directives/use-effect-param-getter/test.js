import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.effect-context', 'use.untracked', 'use.update.absent'],
	description: 'An $effect created by an action re-runs when state it reads through a getter of the parameter changes; a change of the parameter itself, with no update method, neither calls the action again nor re-runs the effect',
	kind: 'runtime',
	html: '<div class="container">{"text":"initial"}</div><button>update tracked state</button><button>Update prop</button>',
	test({ target, assert, logs, flushSync }) {
		const [tracked, prop] = target.querySelectorAll('button');
		prop.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div class="container">{"text":"updated"}</div><button>update tracked state</button><button>Update prop</button>');
		tracked.click();
		flushSync();
		assert.deepEqual(logs, [['action $effect', 0], ['action $effect', 1]]);
	}
});

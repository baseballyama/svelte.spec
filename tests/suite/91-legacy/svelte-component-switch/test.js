import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.render', 'legacy.svelte-component.switch', 'legacy.svelte-component.falsy'],
	description: 'svelte:component renders the component given by this; when the value changes a new instance is created and then the old one is destroyed; a falsy value renders nothing',
	kind: 'runtime',
	html: '<p>A x</p><button>swap</button><button>none</button>',
	test({ target, assert, flushSync, logs }) {
		const [swap, none] = target.querySelectorAll('button');
		swap.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>B x</p><button>swap</button><button>none</button>');
		assert.deepEqual(logs, ['create A', 'create B', 'destroy A']);
		none.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><button>none</button>');
	}
});

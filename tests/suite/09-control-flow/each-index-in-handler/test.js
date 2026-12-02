import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.unkeyed.positional', 'each.unkeyed.shrink', 'each.unkeyed.grow'],
	description: 'Event handlers inside an unkeyed each block see the current index of their item when the list changes (svelte test each-updates-2)',
	kind: 'runtime',
	html: '<button>add</button>',

	test({ target, assert, flushSync }) {
		const [add] = target.querySelectorAll('button');
		add.click();
		add.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>0|0</button><button>1|1</button>');

		const [, first, second] = target.querySelectorAll('button');
		second.click();
		flushSync();
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button>');

		add.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>0|2</button>');
	}
});

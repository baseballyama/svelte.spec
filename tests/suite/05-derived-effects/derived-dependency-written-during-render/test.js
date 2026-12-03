import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.recompute', 'derived.consistency'],
	description: 'A chain of deriveds read by an if block is still updated after a dependency is written while a child component of the block initializes (svelte sample derived-dep-set-while-rendering)',
	kind: 'runtime',
	html: '<button>show</button><button>hide</button><div>visible</div>',
	test({ assert, target, flushSync }) {
		const [show, hide] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>hide</button>');
		show.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>hide</button><div>visible</div>');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.read', 'bindable.bound.write'],
	description: 'With bind:, assignments in the child update the parent, and parent updates reach the child',
	kind: 'runtime',
	html: '<button>initial</button><p>initial</p><button>parent</button>',

	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>from child</button><p>from child</p><button>parent</button>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>from parent</button><p>from parent</p><button>parent</button>');
	}
});

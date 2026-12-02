import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.read', 'bindable.bound.write'],
	description: 'A legacy-mode parent can bind a bindable prop of a runes-mode child: child assignments update the parent and parent assignments reach the child',
	kind: 'runtime',
	html: '<button>parent</button><p>parent</p><button>parent</button>',

	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child</button><p>child</p><button>parent</button>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>again</button><p>again</p><button>parent</button>');
	}
});

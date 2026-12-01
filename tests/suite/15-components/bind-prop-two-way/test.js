import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.set'],
	description: 'bind:name on a component passes the bound value and propagates assignments made by the child back to the parent binding, in both directions',
	kind: 'runtime',
	html: '<button>child 1</button><button>parent 1</button>',

	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child 2</button><button>parent 2</button>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child 10</button><button>parent 10</button>');
	}
});

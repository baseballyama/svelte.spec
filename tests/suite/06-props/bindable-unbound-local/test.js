import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.unbound.local'],
	description: 'Without bind:, a bindable prop behaves like a normal prop: assignments are local until the parent passes a different value',
	kind: 'runtime',
	html: '<button>a</button><p>a</p><button>parent</button>',

	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>local</button><p>a</p><button>parent</button>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>b</button><p>b</p><button>parent</button>');
	}
});

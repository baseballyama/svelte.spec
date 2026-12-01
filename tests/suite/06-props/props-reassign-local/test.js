import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local', 'props.reassign.parent-wins'],
	description: 'Assigning to a prop overrides it locally without changing the parent; the override lasts until the parent passes a different value',
	kind: 'runtime',
	html: '<button>same</button><button>change</button><button>a</button><p>a</p>',

	test({ target, assert, flushSync }) {
		const [same, change, child] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>same</button><button>change</button><button>local</button><p>a</p>');

		same.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>same</button><button>change</button><button>local</button><p>a</p>');

		change.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>same</button><button>change</button><button>a!</button><p>a!</p>');
	}
});

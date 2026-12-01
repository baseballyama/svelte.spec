import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.local-assignment'],
	description: 'Assigning a prop locally changes its value in the child only, until the parent passes a new value',
	kind: 'runtime',
	html: '<button>1</button><button>parent</button><p>1</p>',
	test({ target, assert, flushSync }) {
		const [child, parent] = target.querySelectorAll('button');
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>11</button><button>parent</button><p>1</p>');
		parent.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>parent</button><p>2</p>');
	}
});

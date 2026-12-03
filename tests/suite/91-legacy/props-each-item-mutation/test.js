import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.each-item'],
	description: 'Mutating an item of an each block whose collection is a prop updates the other expressions of the child that read the prop (ported from runtime-legacy/event-handler-each-context-invalidation)',
	kind: 'runtime',
	html: '<button>false</button><button>true</button><p>on: 1</p>',
	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true</button><button>true</button><p>on: 2</p>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true</button><button>false</button><p>on: 1</p>');
	}
});

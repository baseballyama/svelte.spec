import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default-not-restored'],
	description: 'Once a prop has had a defined value, it becomes undefined (not the default) when the parent passes undefined',
	kind: 'runtime',
	html: '<p>x</p><p>fallback</p><button>1</button><button>2</button>',
	test({ target, assert, flushSync }) {
		const [one, two] = target.querySelectorAll('button');
		one.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p></p><p>y</p><button>1</button><button>2</button>');
		two.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p></p><p></p><button>1</button><button>2</button>');
	}
});

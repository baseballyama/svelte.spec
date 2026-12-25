import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default-not-restored'],
	description: 'A value that the parent replaces by undefined again before a flush, and that nothing read, has not been passed: the prop keeps its default value',
	kind: 'runtime',
	html: '<button>give</button><button>show</button>',
	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) {
			button.click();
			flushSync();
		}
		assert.htmlEqual(target.innerHTML, '<p>default</p><button>give</button><button>show</button>');
	}
});

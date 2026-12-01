import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.independent'],
	description: 'Each component element creates its own instance with its own state',
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [a] = target.querySelectorAll('button');
		a.click();
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>0</button>');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.distinct"],
	description: "Two $state declarations initialized with the same object are independent",
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [first, second] = target.querySelectorAll('button');
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>0</button>');

		second.click();
		second.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>2</button>');
	}
});

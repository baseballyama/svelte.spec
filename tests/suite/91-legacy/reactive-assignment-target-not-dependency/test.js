import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'A variable that is only the target of = assignments (directly or as the object of a member target) is not a dependency',
	kind: 'runtime',
	html: '<button>a</button><button>out</button><p>0 0</p>',
	test({ target, assert, flushSync }) {
		const [a, out] = target.querySelectorAll('button');
		out.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>out</button><p>99 0</p>');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>out</button><p>1 0,1</p>');
	}
});

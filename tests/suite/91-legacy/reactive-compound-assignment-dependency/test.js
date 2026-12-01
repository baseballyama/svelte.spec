import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'The target of a compound assignment is a dependency of the statement',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>a</button><button>t</button><p>0</p>',
	test({ target, assert, flushSync }) {
		const [a, t] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>t</button><p>1</p>');
		t.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>t</button><p>101</p>');
	}
});

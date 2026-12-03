import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.reactive'],
	description: 'A fallback that is not simple (a call) and is in use is re-evaluated when state it reads changes; it is ignored while a value is passed',
	kind: 'runtime',
	html: '<button>10</button><button>5</button>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>20</button><button>5</button>');
	}
});

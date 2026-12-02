import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.mutate.proxy'],
	description: 'A prop reads the value passed by the parent itself (the same state proxy, so identity checks hold), and mutations through it update every reader (ported from runtime-runes/props-equality)',
	kind: 'runtime',
	html: '<button>a true</button><button>b true</button><button>a true</button><button>b true</button><button>a true</button><button>b true</button>',

	test({ target, assert, flushSync }) {
		const expected = (a) => `<button>${a} true</button><button>b true</button>`.repeat(3);
		for (const [index, name] of [[0, 'a+'], [2, 'a++'], [4, 'a+++']]) {
			target.querySelectorAll('button')[index].click();
			flushSync();
			assert.htmlEqual(target.innerHTML, expected(name));
		}
	}
});

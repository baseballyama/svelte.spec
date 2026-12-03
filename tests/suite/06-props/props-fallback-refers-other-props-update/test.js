import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.reactive', 'props.fallback.reapply'],
	description: 'A fallback that is not simple (a call) and reads another prop follows changes of that prop while in use, and is used again after the parent passes undefined',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>1 2</p>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>2 4</p>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>2 100</p>');
		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>3 100</p>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>a</button><button>b</button><p>3 6</p>');
	}
});

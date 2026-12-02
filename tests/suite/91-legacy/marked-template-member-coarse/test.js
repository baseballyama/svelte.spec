import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse'],
	description: 'In a marked legacy component a call expression is updated only when one of its own references changes; a function binding that is not reassigned is not a dependency',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>1</p><p>1</p><button>count</button><button>obj</button>',
	test({ target, assert, flushSync }) {
		const [count, obj] = target.querySelectorAll('button');
		count.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>1</p><button>count</button><button>obj</button>');
		obj.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><p>2</p><button>count</button><button>obj</button>');
	}
});

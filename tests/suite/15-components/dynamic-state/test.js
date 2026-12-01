import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive', 'component.dynamic.switch', 'component.dynamic.nullish'],
	description: 'In runes mode, a component element whose name is a $state binding is re-evaluated; a new value destroys the old instance and creates a new one; null and undefined render nothing',
	kind: 'runtime',
	html: '<button>swap</button><button>clear</button><button>undefine</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		const [swap, clear, undefine] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['mount A']);

		swap.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><button>clear</button><button>undefine</button><p>B</p>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B']);

		clear.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><button>clear</button><button>undefine</button>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B', 'destroy B']);

		swap.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><button>clear</button><button>undefine</button><p>A</p>');

		undefine.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><button>clear</button><button>undefine</button>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B', 'destroy B', 'mount A', 'destroy A']);
	}
});

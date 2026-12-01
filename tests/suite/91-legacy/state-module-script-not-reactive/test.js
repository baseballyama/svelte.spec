import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.module-script'],
	description: 'Variables of the module script are not reactive in legacy mode',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: false },
	html: '<button>m</button><button>i</button><p>0 0</p>',
	test({ target, assert, flushSync }) {
		const [m, i] = target.querySelectorAll('button');
		m.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>m</button><button>i</button><p>0 0</p>');
		i.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>m</button><button>i</button><p>1 1</p>');
	}
});

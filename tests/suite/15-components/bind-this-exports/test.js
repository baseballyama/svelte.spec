import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.component', 'bind.this.timing', 'component.mount.returns'],
	description: 'bind:this on a component binds its instance exports object; it is available to the effects and onMount callbacks of the parent, and exported state is read and written through it',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button><button>set</button>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['script', undefined], ['onMount', 'counter', 'function'], ['effect', 0]]);
		const [inc, set] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><button>inc</button><button>set</button>');
		set.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>10</p><button>inc</button><button>set</button>');
		assert.deepEqual(logs.slice(3), [['effect', 1], ['effect', 10]]);
	}
});

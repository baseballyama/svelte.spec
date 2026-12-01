import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset'],
	description: 'reset removes the failed snippet and creates the content anew',
	kind: 'runtime',
	html: '<button>0</button><button>break</button>',
	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>break</button>');
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>reset</button><button>break</button>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>break</button>');
		assert.deepEqual(logs, ['init', 'init']);
	}
});

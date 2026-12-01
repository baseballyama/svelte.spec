import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.render", "snippet.raw.getters", "snippet.raw.setup", "snippet.raw.teardown", "snippet.raw.not-reactive"],
	description: "createRawSnippet: render is called once, setup receives the inserted element and its effects track the getters, the teardown runs on destroy (client only; server and hydration are tested separately)",
	kind: "runtime",
	modes: ["client"],
	html: "<button>inc</button><button>hide</button><p>count: 1</p>",

	test({ target, assert, flushSync, logs }) {
		const [inc, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['render', 'setup p']);
		const p = target.querySelector('p');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>hide</button><p>count: 2</p>');
		assert.equal(target.querySelector('p'), p);
		assert.deepEqual(logs, ['render', 'setup p']);
		hide.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>hide</button>');
		assert.deepEqual(logs, ['render', 'setup p', 'teardown']);
	}
});

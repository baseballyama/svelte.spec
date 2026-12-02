import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete", "state.proxy.ownkeys"],
	description: "A derived of Object.keys of a state proxy updates when a key is deleted and when it is added again (port of runtime-runes/delete-proxy-key)",
	kind: 'runtime',
	html: '<button>delete</button><button>add</button><p>test</p>',

	test({ target, assert, flushSync }) {
		const [del, add] = target.querySelectorAll('button');
		del.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>delete</button><button>add</button>');
		add.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>delete</button><button>add</button><p>test</p>');
	}
});

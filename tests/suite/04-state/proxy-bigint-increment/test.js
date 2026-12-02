import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-notify", "state.decl.write"],
	description: "Incrementing a bigint property of a state proxy updates the template, and reassigning the variable to a new object does too (port of runtime-runes/bigint-increment-mutation)",
	kind: 'runtime',
	html: '<button>mutate</button><button>reassign</button><p>0</p>',

	test({ target, assert, flushSync }) {
		const [mutate, reassign] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><button>reassign</button><p>1</p>');
		reassign.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><button>reassign</button><p>0</p>');
	}
});

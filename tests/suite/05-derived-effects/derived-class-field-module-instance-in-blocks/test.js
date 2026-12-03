import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.deps.dynamic"],
	description: "A derived class field of an instance created in the module script, whose expression calls a method that reads two state fields, is reactive when it is read by an each block inside an if branch that is repeatedly destroyed and re-created (ported from runtime-runes/effect-dependencies)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	html: "<div><button>A</button><button>B</button></div><div>A</div>",
	test({ assert, target, logs, flushSync, raf }) {
		const [b1, b2] = target.querySelectorAll('button');
		for (let i = 0; i < 2; i++) {
			b1.click();
			flushSync();
			assert.htmlEqual(target.innerHTML, '<div><button>A</button><button>B</button></div><div>A</div>');
			b2.click();
			flushSync();
			assert.htmlEqual(target.innerHTML, '<div><button>A</button><button>B</button></div><div>B 12</div>');
		}
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><button>A</button><button>B</button></div><div>A</div>');
	}
});

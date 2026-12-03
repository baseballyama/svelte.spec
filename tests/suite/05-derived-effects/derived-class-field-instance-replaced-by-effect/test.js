import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.deps.sync"],
	description: "Derived fields that read a state field assigned in the constructor stay reactive to mutations of that state after the instance is replaced by a user effect (ported from runtime-runes/derived-unowned-3)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Activate</button><button>Toggle</button> neighba neighba');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Activate</button><button>Toggle</button> zeeba zeeba');
	}
});

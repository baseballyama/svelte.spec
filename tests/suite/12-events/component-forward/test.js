import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.component.forward"],
	description: "A component spreading its rest props onto an element forwards event handlers",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button>',
	test({ target, assert, logs, flushSync, window }) {
		const button = target.querySelector('button');
		button.click();
		button.dispatchEvent(new window.Event('ping'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		assert.deepEqual(logs, ['ping']);
	}
});

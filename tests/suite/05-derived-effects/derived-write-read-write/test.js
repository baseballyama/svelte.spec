import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.read.current","derived.equality"],
	description: "Reading a derived between two writes that leave its value unchanged does not prevent the template from showing the final value (ported from runtime-runes/derived-write-read-write-read)",
	kind: "runtime",
	html: "<button>1</button>",
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [0, 0]);
		assert.htmlEqual(target.innerHTML, '<button>0</button>');
	}
});

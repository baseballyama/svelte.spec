import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.module.import-reactive", "state.proxy.get-deep", "state.module.shared"],
	description: "A nested state proxy read from module-script state and exported is reactive in the component and in a child that imports it (port of runtime-runes/proxied-state-property-access)",
	kind: 'runtime',
	html: '<button>click true</button> Child: true',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>click false</button> Child: false');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>click true</button> Child: true');
	}
});

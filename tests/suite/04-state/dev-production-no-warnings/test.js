import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.production", "state.dev.console-log", "state.dev.assignment-value-stale", "state.dev.ownership-mutation", "state.snapshot.warning-prod"],
	description: "In production mode, logging a proxy, a stale assignment value, a proxy equality mismatch, an uncloneable snapshot and an unowned mutation emit no warning",
	kind: 'runtime',
	html: '<button>run</button><button>0</button><p></p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [run, child] = target.querySelectorAll('button');
		run.click();
		flushSync();
		child.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>run</button><button>1</button><p>false false true function</p>');
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.untracked'],
	description: 'A handler called synchronously from a template expression may write state: the write is not a write inside a reaction, and the expression does not depend on what the handler reads (ported from runtime-runes/event-context)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>1</button>',
	ssrHtml: '<button>0</button>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		button.click();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
	}
});

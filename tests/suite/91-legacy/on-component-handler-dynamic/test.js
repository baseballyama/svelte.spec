import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.handler-dynamic', 'legacy.on.component-once'],
	description: 'When the handler of an on: directive on a component changes, the next event calls the new handler; with once only the first event is handled (ported from runtime-legacy/component-event-handler-dynamic and component-event-handler-modifier-once-dynamic)',
	kind: 'runtime',
	html: '<button>update</button><button>0</button><button>0</button>',
	test({ target, assert, flushSync }) {
		const [update, plain, once] = target.querySelectorAll('button');
		plain.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><button>1</button><button>1</button>');
		update.click();
		flushSync();
		once.click();
		plain.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><button>21</button><button>21</button>');
		once.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><button>21</button><button>21</button>');
	}
});

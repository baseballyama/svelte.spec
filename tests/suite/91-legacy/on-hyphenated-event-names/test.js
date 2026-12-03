import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.syntax', 'legacy.on.element', 'legacy.on.component', 'legacy.on.forward'],
	description: 'Event types may contain hyphens, on elements, on components and in forwarding directives (ported from runtime-legacy/event-handler-sanitize and event-handler-shorthand-sanitized)',
	kind: 'runtime',
	html: '<div>toggle</div><button>toggle</button><span>forward</span>',
	test({ target, assert, flushSync, logs, window }) {
		target.querySelector('div').dispatchEvent(new window.Event('some-event'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>toggle</div><button>toggle</button><span>forward</span><p>hello!</p>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>toggle</div><button>toggle</button><span>forward</span>');
		target.querySelector('span').dispatchEvent(new window.Event('click-now'));
		assert.deepEqual(logs, ['click-now']);
	}
});

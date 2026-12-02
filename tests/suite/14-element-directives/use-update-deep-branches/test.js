import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update.deep'],
	description: 'DeepRead reads a Date held by a state proxy (a SvelteDate), calls the prototype getters of a class instance held by a state proxy, and terminates on a cyclic state proxy; an EventTarget is not traversed, whether it is the value or held by a state proxy; a plain object value is read only one level deep, so a state proxy held by a nested plain object is not read',
	kind: 'runtime',
	html: '<button>date</button><button>getter</button><button>cycle</button><button>inner</button><div id="date"></div><div id="getter"></div><div id="cycle"></div><div id="event-target"></div><div id="in-event-target"></div><div id="nested"></div><div id="direct"></div>',
	test({ target, assert, logs, flushSync }) {
		const [date, getter, cycle, inner] = target.querySelectorAll('button');
		date.click();
		flushSync();
		assert.deepEqual(logs, ['date']);
		getter.click();
		flushSync();
		assert.deepEqual(logs, ['date', 'getter']);
		cycle.click();
		flushSync();
		assert.deepEqual(logs, ['date', 'getter', 'cycle']);
		inner.click();
		flushSync();
		// only the plain object holding the proxy directly reads it
		assert.deepEqual(logs, ['date', 'getter', 'cycle', 'direct']);
	}
});

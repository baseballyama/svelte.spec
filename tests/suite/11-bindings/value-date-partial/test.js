import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.date-partial'],
	description: 'When the bound value of a date input becomes falsy while its value property is the empty String (as while a date is partially typed), the binding effect does not write the value property; a truthy value is written. jsdom cannot hold a partially typed date, so the value property is replaced by an accessor that reads the empty String and logs writes',
	kind: 'runtime',
	ssrHtml: '<input type="date" value="2020-01-01" /><button>null</button><button>undefined</button><button>empty</button><button>set</button>',

	test({ target, assert, flushSync, logs }) {
		const [input] = target.querySelectorAll('input');
		const [toNull, toUndefined, toEmpty, toDate] = target.querySelectorAll('button');
		assert.equal(input.value, '2020-01-01');
		Object.defineProperty(input, 'value', {
			configurable: true,
			get: () => '',
			set: (v) => console.log(`value = ${JSON.stringify(v)}`)
		});

		for (const button of [toNull, toUndefined, toEmpty]) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, []);

		toDate.click();
		flushSync();
		assert.deepEqual(logs, ['value = "2021-02-03"']);
	}
});

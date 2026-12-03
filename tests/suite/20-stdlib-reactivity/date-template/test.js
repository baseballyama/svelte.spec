import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.date.getter', 'lib.reactivity.date.constructor'],
	description: 'The template of a component re-renders the reading methods of a SvelteDate that writing methods called by event handlers change (ported from runtime-runes/reactive-date, with UTC methods so that the result does not depend on the time zone)',
	kind: 'runtime',
	html: '<output><p>0</p><p>0</p><p>15</p><p>1708700400000</p><p>Fri, 23 Feb 2024 15:00:00 GMT</p></output><button>1 second</button><button>1 minute</button><button>1 hour</button>',

	test({ target, assert, flushSync }) {
		const [s, min, h] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		s.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1</p><p>0</p><p>15</p><p>1708700401000</p><p>Fri, 23 Feb 2024 15:00:01 GMT</p>');
		min.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1</p><p>1</p><p>15</p><p>1708700461000</p><p>Fri, 23 Feb 2024 15:01:01 GMT</p>');
		h.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1</p><p>1</p><p>16</p><p>1708704061000</p><p>Fri, 23 Feb 2024 16:01:01 GMT</p>');
	}
});

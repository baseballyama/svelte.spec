import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.property', 'attr.server.translate', 'attr.server.hidden', 'attr.spread.update'],
	description: 'hidden and translate on an element with a spread attribute are applied through their properties (and updated), and serialized like the other attributes on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>toggle</button> <div hidden="" id="1">a</div> <div translate="no">b</div> <div translate="yes">c</div> <div translate="no">d</div>',
	test: ({ target, assert, flushSync }) => {
		const [a, b, c, d] = target.querySelectorAll('div');
		assert.deepEqual([b.translate, c.translate, d.translate], [false, true, false]);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(a.hidden, false);
		assert.equal(a.hasAttribute('hidden'), false);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(a.hidden, true);
	}
});

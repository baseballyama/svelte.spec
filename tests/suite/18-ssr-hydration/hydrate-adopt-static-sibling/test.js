import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt'],
	description: 'Elements with static attributes that follow or precede a text sibling (static or dynamic) keep their attributes and properties after hydration, as after mount: checked inputs are checked, dir and title are kept (ports of hydration/input-checked-attribute-sibling and element-dir-attribute-sibling)',
	kind: 'runtime',
	// no html: whether hydration keeps the checked content attribute of an input is a question of 02-markup (attr.runtime.hydration-remove-defaults); only the properties are compared
	test({ target, assert }) {
		assert.equal(target.textContent.replace(/\s+/g, ' ').trim(), '. text. 11');
		assert.deepEqual([...target.children].map((e) => e.tagName), ['INPUT', 'P', 'INPUT', 'B']);
		const [a, b] = target.querySelectorAll('input');
		assert.equal(a.checked, true);
		assert.equal(b.checked, true);
		assert.equal(target.querySelector('p').dir, 'rtl');
		assert.equal(target.querySelector('b').title, 'static');
	}
});

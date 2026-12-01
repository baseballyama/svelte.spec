import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-write', 'legacy.props.rest-props-delete'],
	description: 'A local override of a $$restProps property holds until the parent passes a new value; a deleted property stays deleted after later parent updates',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const p = () => target.querySelector('p').textContent;
		const [set, del, parent] = target.querySelectorAll('button');
		assert.equal(p(), '0 {"b":1,"c":"C"} {"a":0,"b":1,"c":"C"}');
		set.click();
		flushSync();
		assert.equal(p(), '0 {"b":"local","c":"C"} {"a":0,"b":1,"c":"C"}');
		del.click();
		flushSync();
		assert.equal(p(), '0 {"b":"local"} {"a":0,"b":1,"c":"C"}');
		parent.click();
		flushSync();
		assert.equal(p(), '0 {"b":2} {"a":0,"b":2,"c":"C"}');
	}
});

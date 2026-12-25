import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.record', 'ce.attr.change', 'ce.attr.change-same', 'ce.reflect.same-value', 'ce.reflect.update', 'sec-setinstanceprop'],
	description: 'In a legacy component every prop is bindable: an assignment by the component (or to the property of the element) writes the props record, so setting the observed attribute to a value whose conversion is the assigned value changes nothing (also NaN), and any other value is applied and written back (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const create = async (n) => {
			const el = document.createElement('ce-t-same-record-legacy');
			el.setAttribute('n', n);
			document.body.append(el);
			await Promise.resolve();
			flushSync();
			return el;
		};
		const set = (el, n) => {
			el.setAttribute('n', n);
			flushSync();
			return [el.n, el.getAttribute('n'), el.shadowRoot.textContent];
		};
		const el = await create('7');
		for (const write of [() => el.assign(8), () => (el.n = 8)]) {
			write();
			flushSync();
			assert.equal(el.getAttribute('n'), '8');
			// the assignment wrote the record: 008 is the value it holds, 007 is not
			assert.deepEqual(set(el, '008'), [8, '008', '8']);
			assert.deepEqual(set(el, '007'), [7, '7', '7']);
		}
		el.remove();

		const afterNaN = async (write) => {
			const el = await create('7');
			write(el);
			flushSync();
			assert.equal(el.getAttribute('n'), 'NaN');
			const [value, attribute] = set(el, 'abc');
			assert.ok(Number.isNaN(value));
			el.remove();
			return attribute;
		};
		assert.equal(await afterNaN((el) => el.assign(NaN)), 'abc');
		assert.equal(await afterNaN((el) => (el.n = NaN)), 'abc');
	}
});

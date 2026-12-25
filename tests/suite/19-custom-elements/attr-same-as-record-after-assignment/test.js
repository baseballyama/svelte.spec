import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.record', 'ce.attr.change', 'ce.attr.change-same', 'ce.reflect.same-value', 'ce.reflect.update', 'sec-setinstanceprop'],
	description: 'After the component (or a property of the element) assigned another value, setting the observed attribute to a value whose conversion the props record already holds changes neither the prop nor the attribute; a value that the record does not hold is applied, and the attribute is rewritten only if the value of the prop changes; a String that converts to NaN is rewritten to NaN when the NaN of the prop came from an assignment (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const create = async (n) => {
			const el = document.createElement('ce-t-same-record-runes');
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
			// the record still holds 7: the prop keeps the assigned value
			assert.deepEqual(set(el, '007'), [8, '007', '8']);
			// the record changes from 7 to 8, the value of the prop does not change
			assert.deepEqual(set(el, '008'), [8, '008', '8']);
			// the record changes from 8 to 7, and so does the prop
			assert.deepEqual(set(el, '07'), [7, '7', '7']);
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
		assert.equal(await afterNaN((el) => el.assign(NaN)), 'NaN');
		assert.equal(await afterNaN((el) => (el.n = NaN)), 'NaN');
	}
});

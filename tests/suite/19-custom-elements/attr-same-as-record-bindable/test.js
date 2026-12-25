import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.record', 'ce.attr.change', 'ce.reflect.same-value', 'ce.reflect.update', 'sec-setinstanceprop'],
	description: 'An assignment to a bindable prop writes the props record of the host when the record has the prop, so an attribute is compared with the assigned value; when the record does not have the prop, the assignment is local (a String that converts to NaN is rewritten after a local assignment of NaN, and stays after one that wrote the record) (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const create = async (n) => {
			const el = document.createElement('ce-t-same-record-bindable');
			if (n !== undefined) el.setAttribute('n', n);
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
		for (const write of [(el, v) => el.assign(v), (el, v) => (el.n = v)]) {
			const el = await create('7');
			write(el, 8);
			flushSync();
			assert.deepEqual(set(el, '008'), [8, '008', '8']);
			assert.deepEqual(set(el, '007'), [7, '7', '7']);
			write(el, NaN);
			flushSync();
			assert.deepEqual(set(el, 'abc'), [NaN, 'abc', 'NaN']);
			el.remove();

			const absent = await create();
			write(absent, NaN);
			flushSync();
			assert.deepEqual(set(absent, 'abc'), [NaN, 'NaN', 'NaN']);
			absent.remove();
		}
	}
});

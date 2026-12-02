import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-number'],
	description: 'Number attributes are converted with ToNumber: white space, exponents, hexadecimal, Infinity and -0 follow ToNumber; an absent attribute provides no value (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-number-edge');
		document.body.append(el);
		await Promise.resolve();
		const p = () => el.shadowRoot.querySelector('p').textContent;
		assert.equal(p(), 'string fallback');
		const cases = [
			[' 2 ', '2'],
			['1e3', '1000'],
			['0x10', '16'],
			['-0', '-0'],
			['Infinity', 'Infinity'],
			['1_000', 'NaN'],
			['12px', 'NaN']
		];
		for (const [value, expected] of cases) {
			el.setAttribute('n', value);
			flushSync();
			assert.equal(p(), 'number ' + expected, value);
		}
		el.remove();
	}
});

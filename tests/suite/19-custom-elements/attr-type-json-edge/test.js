import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-json'],
	description: 'Object attributes are parsed with JSON.parse whatever the JSON value (number, string, Boolean, null, nested, unicode); the empty String is passed unchanged and an absent attribute provides no value (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-json-edge');
		document.body.append(el);
		await Promise.resolve();
		const p = () => el.shadowRoot.querySelector('p').textContent;
		assert.equal(p(), 'string "fallback"');
		const cases = [
			['0', 'number 0'],
			['"str"', 'string "str"'],
			['true', 'boolean true'],
			['null', 'object null'],
			['{"a":[{"b":"é"}]}', 'object {"a":[{"b":"é"}]}'],
			[' [1] ', 'object [1]'],
			['', 'string ""']
		];
		for (const [value, expected] of cases) {
			el.setAttribute('obj', value);
			flushSync();
			assert.equal(p(), expected, value);
		}
		el.remove();
	}
});

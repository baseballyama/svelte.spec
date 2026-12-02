import { defineTest } from '#harness';

export default defineTest({
	spec: [
		'ce.attr.name-default',
		'ce.attr.name-configured',
		'ce.attr.type-json',
		'ce.reflect.update',
		'ce.reflect.json',
		'ce.reflect.attribute-name'
	],
	description: 'Ported from custom-elements-samples/camel-case-attribute: camelCase props set through lowercased and configured attributes, and through properties; reflected props write their attributes (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-camel-case camelcase2="Hello" camel-case="world" an-array="[1,2]"></ce-t-camel-case>';
		await Promise.resolve();
		const el = host.firstChild;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<h1>Hello world!</h1> <p>1</p><p>2</p>');
		el.setAttribute('camel-case', 'universe');
		el.setAttribute('an-array', '[3,4]');
		el.setAttribute('camelcase2', 'Hi');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<h1>Hi universe!</h1> <p>3</p><p>4</p>');
		assert.htmlEqual(host.innerHTML, '<ce-t-camel-case camelcase2="Hi" camel-case="universe" an-array="[3,4]"></ce-t-camel-case>');
		el.camelCase = 'galaxy';
		el.camelCase2 = 'Hey';
		el.anArray = [5, 6];
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<h1>Hey galaxy!</h1> <p>5</p><p>6</p>');
		assert.htmlEqual(host.innerHTML, '<ce-t-camel-case camelcase2="Hey" camel-case="universe" an-array="[5,6]"></ce-t-camel-case>');
		host.remove();
	}
});

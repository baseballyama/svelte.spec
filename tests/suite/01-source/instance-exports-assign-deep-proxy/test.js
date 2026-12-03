import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.instance-export-assign-state'],
	description: 'Assigning an array to an exported $state through the instance exports object stores a deeply reactive proxy: later mutations update the instance',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p></p>',

	test({ instance, target, assert, flushSync }) {
		instance.list = ['a'];
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>a</p>');
		instance.list.push('b');
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>a,b</p>');
	}
});

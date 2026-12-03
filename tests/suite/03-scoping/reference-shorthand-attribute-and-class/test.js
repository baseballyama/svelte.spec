import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The name of a shorthand attribute {name} and of a shorthand class: directive are references resolved through template scopes: inside the each block they denote the context bindings, also after the outer bindings change',
	kind: 'runtime',
	html: '<button>change</button><p title="outer">outer</p><p class="active" title="inner">inner</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p title="changed">outer</p><p class="active" title="inner">inner</p>');
	}
});

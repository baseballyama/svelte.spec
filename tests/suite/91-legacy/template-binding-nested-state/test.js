import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse'],
	description: 'In a marked legacy component, the state nested in the value of a prop, of a const tag, of a then binding and of a let: binding is a static dependency of a template expression that reads a property of the binding (client only: the module state is shared by the modes)',
	kind: 'runtime',
	html: '<p>1</p><p>1</p><p>1</p><p>1</p><button>x</button>',
	modes: ['client'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2</p><p>2</p><p>2</p><p>2</p><button>x</button>');
	}
});

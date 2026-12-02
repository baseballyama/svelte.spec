import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update', 'use.update.deep'],
	description: 'update is called both when a property of the state proxy parameter is mutated and when the binding is reassigned, and state it writes updates the template',
	kind: 'runtime',
	html: '<button>mutate</button><button>reassign</button><div>0</div>',
	async test({ target, assert, tick }) {
		const [mutate, reassign] = target.querySelectorAll('button');
		mutate.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><button>reassign</button><div>1</div>');
		reassign.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>mutate</button><button>reassign</button><div>2</div>');
	}
});

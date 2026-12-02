import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.component', 'bind.component.dynamic'],
	description: 'bind:this on svelte:component assigns null when the component becomes falsy and the new instance when it is set again (from the Svelte test bind-this-proxy)',
	kind: 'runtime',
	html: '<button>toggle</button><div>Hello world</div>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div>Hello world</div>');
		assert.deepEqual(logs, ['exported', null, 'exported']);
	}
});

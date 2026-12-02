import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.this.each'],
	description: 'bind:this to a member of a plain object reached through a prop and an each index assigns the element to that object (from the Svelte test each-bind-this-member)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	get props() {
		return { items: [{ src: 'a.png' }] };
	},

	test({ target, assert, props }) {
		assert.equal(props.items[0].img, target.querySelector('img'));
	}
});

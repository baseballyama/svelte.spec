import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.dynamic', 'bind.this.component'],
	description: 'Prop bindings and bind:this on a dynamic component and on svelte:component apply to the current instance: after a switch the new instance reads and assigns the bound prop, and bind:this refers to the new instance',
	kind: 'runtime',
	ssrHtml: '<button class="a">A x</button><button class="a">A y</button><button class="switch">switch</button><output>x  y </output>',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const click = (selector, index = 0) => {
			target.querySelectorAll(selector)[index].click();
			flushSync();
		};
		assert.equal(output.textContent, 'x A y A');
		click('.a', 0);
		click('.a', 1);
		assert.equal(output.textContent, 'xa A ya A');
		click('.switch');
		assert.equal(output.textContent, 'xa B ya B');
		assert.equal(target.querySelectorAll('.b')[0].textContent, 'B xa');
		click('.b', 0);
		click('.b', 1);
		assert.equal(output.textContent, 'xab B yab B');
	}
});

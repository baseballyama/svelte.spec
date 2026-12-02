import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.bind-member'],
	description: 'bind:this to a member of the collection accessed through the index stores the element of each item (svelte test each-bind-this-member)',
	kind: 'runtime',
	html: '<img src="a.png" alt="slide 0"><img src="b.png" alt="slide 1"><p>a.png,b.png</p>',
	ssrHtml: '<img src="a.png" alt="slide 0"><img src="b.png" alt="slide 1"><p>,</p>',

	test({ target, assert }) {
		const imgs = target.querySelectorAll('img');
		assert.equal(imgs.length, 2);
	}
});

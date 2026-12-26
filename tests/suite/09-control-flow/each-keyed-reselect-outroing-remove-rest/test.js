import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.remove', 'each.remove-transition'],
	description: "A flush that selects an outroing item again, while another item removed with it has finished its outro, removes the other items that are not in the list any longer: they play their outros and leave the document (client and hydrate: the updates are made by the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, raf }) {
		const [first, second] = target.querySelectorAll('button');
		const keys = () => [...target.querySelectorAll('p')].map((p) => p.dataset.key);
		first.click();
		flushSync();
		raf.tick(60); // the outro of 2 has finished, that of 1 has not
		second.click();
		flushSync();
		raf.tick(500);
		assert.deepEqual(keys(), ['1']);
	}
});

import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.listener"],
	description: "The change listener is added on the first reactive read and removed when no reaction depends on current",
	kind: "runtime",

	async test({ module: m, assert, window, flushSync }) {
		const mq = new m.MediaQuery('(min-width: 13px)');
		const list = window.__specMedia.lists.at(-1);
		const log = [];
		const add = list.addEventListener.bind(list);
		const remove = list.removeEventListener.bind(list);
		list.addEventListener = (type, ...rest) => {
			log.push(`add ${type}`);
			return add(type, ...rest);
		};
		list.removeEventListener = (type, ...rest) => {
			log.push(`remove ${type}`);
			return remove(type, ...rest);
		};
		mq.current;
		assert.deepEqual(log, []);
		const s1 = m.watch([], () => mq.current);
		const s2 = m.watch([], () => mq.current);
		flushSync();
		assert.deepEqual(log, ['add change']);
		s1();
		s2();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['add change', 'remove change']);
	}
});

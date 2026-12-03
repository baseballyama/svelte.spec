import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.effect-context', 'attach.tracking', 'attach.change'],
	description: 'Effects created by an attachment are destroyed when the attachment is cleaned up because it re-runs (attach.tracking) or its value changes (attach.change), before the attachment is called again, and do not re-run afterwards',
	kind: 'runtime',
	html: '<button>n</button><button>swap</button><button>color</button><div></div><p></p>',
	test({ target, assert, logs, flushSync }) {
		const [n, swap, color] = target.querySelectorAll('button');
		const take = () => {
			const copy = logs.map((l) => (Array.isArray(l) ? l.join(' ') : l));
			logs.length = 0;
			return copy;
		};
		const before = (list, a, b) => assert.ok(list.indexOf(a) !== -1 && list.indexOf(a) < list.indexOf(b), `${a} before ${b}: ${list}`);

		assert.deepEqual(take().sort(), ['attach first', 'attach tracked 0', 'effect first red', 'effect tracked 0 red'].sort());

		n.click();
		flushSync();
		let list = take();
		assert.deepEqual([...list].sort(), ['attach tracked 1', 'cleanup tracked 0', 'effect cleanup tracked 0', 'effect tracked 1 red'].sort());
		before(list, 'effect cleanup tracked 0', 'attach tracked 1');
		before(list, 'cleanup tracked 0', 'attach tracked 1');

		swap.click();
		flushSync();
		list = take();
		assert.deepEqual([...list].sort(), ['attach second', 'cleanup first', 'effect cleanup first', 'effect second red'].sort());
		before(list, 'effect cleanup first', 'attach second');
		before(list, 'cleanup first', 'attach second');

		color.click();
		flushSync();
		assert.deepEqual(take().sort(), ['effect cleanup second', 'effect cleanup tracked 1', 'effect second blue', 'effect tracked 1 blue'].sort(), 'only the effects of the current attachments re-run');
	}
});

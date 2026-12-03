import { defineTest } from '#harness';

const sort = (list) => list.map((l) => l.join(' ')).sort();

export default defineTest({
	spec: ['use.special-elements', 'attach.special-elements', 'use.destroy', 'attach.cleanup', 'attach.tracking'],
	description: 'On svelte:window, svelte:document and svelte:body, an attachment re-runs against the same target when state it read changes, and when the component that renders them is destroyed the destroy of each action and the cleanup of each attachment run once (the relative order across the three targets is implementation-defined, Annex E, so it is not asserted)',
	kind: 'runtime',
	html: '<button>inc</button><button>hide</button><p>0</p>',
	test({ target, assert, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		assert.deepEqual(sort(logs), [
			'action body',
			'action document',
			'action window',
			'attach body 0',
			'attach document 0',
			'attach window 0'
		]);
		logs.length = 0;
		inc.click();
		flushSync();
		assert.deepEqual(sort(logs), [
			'attach body 1',
			'attach document 1',
			'attach window 1',
			'cleanup body',
			'cleanup document',
			'cleanup window'
		]);
		for (const k of ['window', 'document', 'body']) {
			const own = logs.filter((l) => l[1] === k).map((l) => l[0]);
			assert.deepEqual(own, ['cleanup', 'attach'], k);
		}
		logs.length = 0;
		hide.click();
		flushSync();
		assert.deepEqual(sort(logs), [
			'cleanup body',
			'cleanup document',
			'cleanup window',
			'destroy body',
			'destroy document',
			'destroy window'
		]);
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>hide</button>');
	}
});

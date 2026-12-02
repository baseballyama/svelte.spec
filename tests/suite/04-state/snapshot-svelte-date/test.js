import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.date", "state.snapshot.tracking"],
	description: "The snapshot of a SvelteDate is a plain Date with the same time, and a derived snapshot re-runs when the date changes (port of runtime-runes/state-snapshot-svelte-date)",
	kind: 'runtime',
	html: '<button>update</button><p>1970-01-01T00:00:00.000Z</p>',

	async test({ target, assert, tick }) {
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>update</button><p>1970-01-02T00:00:00.000Z</p>');
	}
});

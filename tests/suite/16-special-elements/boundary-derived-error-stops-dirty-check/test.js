import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'reactivity.derived.inert'],
	description: 'When a derived in the content of a boundary throws while the runtime checks whether an effect must run, the boundary handles the exception and the other deriveds that the effect read are not read from the destroyed content, so no derived_inert warning is emitted (client and hydrate: the server does not update)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, warnings, level }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>boom</p><button>inc</button>');
		if (level !== 'language') assert.deepEqual(warnings, []);
	}
});

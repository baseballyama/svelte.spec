import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.proxy', 'reactivity.set.unsafe-mutation.owned'],
	description: 'Instances of SvelteMap, SvelteSet, SvelteDate and SvelteURL and state proxies created while a derived is evaluated can be mutated by that evaluation, also after a nested derived has read them (ported from the svelte sample reactivity-refused-write, writes to local objects)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<output>1 1 5 https://a.com/b?c=d 2 2</output>'
});

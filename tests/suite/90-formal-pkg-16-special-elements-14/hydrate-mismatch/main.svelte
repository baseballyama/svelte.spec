<script>
	import { render } from 'svelte/server';
	import { flushSync, hydrate, unmount } from 'svelte';
	import * as lib from './lib.js';
	import P0 from './P0.svelte';
	import P1 from './P1.svelte';
	import P2 from './P2.svelte';
	import P3 from './P3.svelte';

	const programs = [P0, P1, P2, P3];
	export const api = { flushSync, hydrate, unmount, lib, programs };

	// The harness renders this component before it hydrates it: the instance on the server renders the programs.
	const tables = [null, null, [], null];
	globalThis.__pkg16_14 ??= programs.map((P, i) => {
		const rendered = render(P, { transformError: lib.transform(tables[i]) });
		return rendered.body;
	});
</script>

<p>main</p>

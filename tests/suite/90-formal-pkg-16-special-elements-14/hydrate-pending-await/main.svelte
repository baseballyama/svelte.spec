<script>
	import { render } from 'svelte/server';
	import { flushSync, hydrate, unmount } from 'svelte';
	import * as lib from './lib.js';
	import P0 from './P0.svelte';
	import P1 from './P1.svelte';

	const programs = [P0, P1];
	export const api = { flushSync, hydrate, unmount, lib, programs };

	// The harness renders this component before it hydrates it: the instance on the server renders the programs.
	const tables = [null, null];
	globalThis.__pkg16_14 ??= programs.map((P, i) => {
		const rendered = render(P, { transformError: lib.transform(tables[i]) });
		return rendered.then((r) => r.body);
	});
</script>

<p>main</p>

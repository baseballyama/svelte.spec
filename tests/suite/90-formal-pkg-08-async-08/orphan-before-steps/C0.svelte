<script>
	import * as fns from './fns.svelte.js';
	import C1 from './C1.svelte';
	import { api, alive } from './api.svelte.js';

	fns.f0(api).catch(api.rejected);
	const x0 = await api.load(1);
	fns.f1(api).catch(api.rejected);
	fns.f2(api).catch(api.rejected);
</script>

{#if alive[1]}<C1 />{/if}
<p id="t0-1">{x0}</p>

<script>
	import { api, api as io } from './api.js';
	import P12_0 from './P12_0.svelte';

	let { r, s } = $props();
</script>

before <svelte:boundary><P12_0 x0={1} {r} s={r} /></svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

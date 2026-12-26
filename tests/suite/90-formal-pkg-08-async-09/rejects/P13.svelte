<script>
	import { api, api as io } from './api.js';
	import P13_0 from './P13_0.svelte';

	let { r, s } = $props();
</script>

before <svelte:boundary><P13_0 x0={(await api.load(r, 1))} {r} s={r} /></svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

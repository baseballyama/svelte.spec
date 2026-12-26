<script>
	import { api, api as io } from './api.js';
	import P6_0 from './P6_0.svelte';

	let { r, s } = $props();
</script>

<p><svelte:boundary><svelte:boundary><P6_0 x0={1} {r} s={r} />{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary></svelte:boundary></p>

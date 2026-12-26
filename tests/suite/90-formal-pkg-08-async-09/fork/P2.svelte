<script>
	import { api, api as io } from './api.js';
	import P2_0 from './P2_0.svelte';

	let { r, s } = $props();
</script>

<svelte:boundary>gone<P2_0 x0={1} {r} s={r} />{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

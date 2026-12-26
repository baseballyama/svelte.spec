<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

a<svelte:boundary><svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary> ok </svelte:boundary><svelte:boundary>{(await api.load(r, 0))}</svelte:boundary>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary><p><svelte:boundary>{(await api.load(r, 0))}</svelte:boundary></p>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet pending()}P{/snippet}</svelte:boundary>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

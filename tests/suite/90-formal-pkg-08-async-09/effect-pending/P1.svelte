<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{$effect.pending()}<p title={$effect.pending()}>{($effect.pending() + 1)}</p><svelte:boundary>{(await api.load(r, 2))}{#snippet pending()}{$effect.pending()}{/snippet}</svelte:boundary>

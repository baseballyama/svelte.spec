<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary><svelte:boundary>{(await api.load(r, 0))}{#snippet failed(x9)}inner{(await api.load(r, 1))}{/snippet}</svelte:boundary>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

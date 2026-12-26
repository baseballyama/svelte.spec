<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

before <svelte:boundary><svelte:boundary>gone{(await api.load(r, 0))}</svelte:boundary></svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

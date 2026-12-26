<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

before <svelte:boundary><p>{(await api.load(r, 0))}</p>gone{((await api.load(r, 0)) + 1)}</svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

before <svelte:boundary>gone<p>{(await api.load(r, 0))}{((await api.load(r, 1)) + 1)}</p></svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>gone<svelte:boundary>{(await api.load(r, 0))}{#snippet failed(x9)}{(await api.load(r, 2))}{/snippet}</svelte:boundary>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

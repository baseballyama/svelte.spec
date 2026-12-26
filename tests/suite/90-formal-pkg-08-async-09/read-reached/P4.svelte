<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>{api.boom('early')}{#snippet failed(x9)}{(await api.load(r, 0))}{/snippet}</svelte:boundary>

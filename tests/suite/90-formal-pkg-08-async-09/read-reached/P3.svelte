<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>gone{api.boom('early')}{(await api.load(r, 0))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

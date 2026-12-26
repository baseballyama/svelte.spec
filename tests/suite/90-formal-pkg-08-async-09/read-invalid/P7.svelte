<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>c{#snippet pending()}{(await api.load(r, 0))}{/snippet}</svelte:boundary>

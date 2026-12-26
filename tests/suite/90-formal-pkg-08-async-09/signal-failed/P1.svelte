<script>
	import { getAbortSignal } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>{api.last(api.signal(r, getAbortSignal()), 1)}{(await api.load(r, 0))}{#snippet failed(x9)}{api.last(api.signal(r, getAbortSignal()), 2)}{(await api.load(r, 2))}{api.last(api.signal(r, getAbortSignal()), 3)}{x9}{/snippet}</svelte:boundary>

<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<svelte:boundary>{api.last((await api.load(r, 0)), api.last(fork(() => {}), 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

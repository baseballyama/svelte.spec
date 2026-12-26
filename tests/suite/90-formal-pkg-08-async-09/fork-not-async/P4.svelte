<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';
	import P4_0 from './P4_0.svelte';

	let { r, s } = $props();
</script>

<svelte:boundary>gone<P4_0 x0={api.last(fork(() => {}), 1)} {r} s={r} />{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

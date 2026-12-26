<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#await (await api.load(r, 0))}P1{:then x1}{x1}{/await}{#await api.last((await api.load(r, 0)), 1)}{:then x1}gone{/await}{#await api.last(fork(() => {}), (await api.load(r, 0)))}P2{:then x1}{/await}

<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{(0 ? fork(() => {}) : 1)}<svelte:boundary>{fork(() => {})}{#snippet pending()}P{/snippet}</svelte:boundary>

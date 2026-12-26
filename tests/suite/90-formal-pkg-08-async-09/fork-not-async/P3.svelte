<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#if fork(() => {})}{:else}else{/if}

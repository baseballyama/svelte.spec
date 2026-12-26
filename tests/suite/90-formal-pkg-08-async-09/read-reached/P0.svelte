<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#if 0}{(await api.load(r, 0))}{:else}else{/if}{#each [] as x1}{(await api.load(r, 0))}{/each}

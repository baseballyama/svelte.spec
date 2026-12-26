<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#each [1, 2] as x1}{((x1 === 2) ? (await api.load(r, 0)) : 1)}{/each}

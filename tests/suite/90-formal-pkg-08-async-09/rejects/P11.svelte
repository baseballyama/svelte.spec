<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

before <svelte:boundary>{#each [1, 2] as x1}{((x1 === 2) ? (await api.load(r, 0)) : x1)}{/each}</svelte:boundary><svelte:boundary>{(await api.load(r, 1))}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>

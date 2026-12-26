<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

before <svelte:boundary><p title={('a' + (await api.load(r, 0)))}>gone</p>{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>{(await api.load(r, 1))}

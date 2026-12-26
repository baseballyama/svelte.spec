<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

a<svelte:boundary><p>{api.say(r, 1)}</p>{(await api.load(r, 0))}{api.say(r, 2)}{#snippet failed(x9)}F:{x9}{api.say(r, 3)}{/snippet}</svelte:boundary>b

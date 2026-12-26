<script>
	import { api, api as io } from './api.js';
	import P4_0 from './P4_0.svelte';

	let { r, s } = $props();
</script>

before <div title={'x'}><svelte:boundary><P4_0 x0={1} {r} s={r} />{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary></div>{(await api.load(r, 1))}

<svelte:options customRenderer="./a.js" />
<script>
	import C0 from './C0.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
<div><C0 />{state.s}</div>

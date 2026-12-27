<script>
	import { flushSync } from 'svelte';

	let { state } = $props();

	$effect(() => {
		if (state.s === 1) {
			state.t = 1;
			flushSync();
		}
	});

	$effect(() => {
		if (state.t === 1) state.u = 1;
	});
</script>

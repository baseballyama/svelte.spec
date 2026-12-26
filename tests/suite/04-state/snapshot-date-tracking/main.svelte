<script>
	import { SvelteDate } from 'svelte/reactivity';

	const state = $state({ date: new SvelteDate(0) });

	$effect(() => {
		console.log($state.snapshot(state).date.getTime());
	});
</script>

<button onclick={() => state.date.setTime(1000)}>x</button>

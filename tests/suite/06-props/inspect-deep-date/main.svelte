<script>
	import { SvelteDate } from 'svelte/reactivity';

	const state = $state({ date: new SvelteDate(0) });

	$inspect(state).with((type, value) => console.log([type, value.date.getTime()]));
</script>

<button onclick={() => state.date.setTime(1000)}>x</button>

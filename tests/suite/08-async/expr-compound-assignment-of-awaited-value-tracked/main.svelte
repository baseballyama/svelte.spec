<script>
	import { SvelteDate } from 'svelte/reactivity';

	const date = new SvelteDate(0);
	const promise = Promise.resolve(date);
	let total = 0;
	const n = $derived(((total = 1000), (total -= await promise)));
</script>

<button onclick={() => date.setTime(100)}>change</button>
<output>{n}</output>

<script>
	import { SvelteDate } from 'svelte/reactivity';

	$effect(() => {
		const date = new SvelteDate(1);
		const first = $derived(date.getTime());
		console.log(first, date.getTime());
		date.setTime(5);
	});
</script>

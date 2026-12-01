<script>
	import { untrack } from 'svelte';
	let a = $state(0);
	let b = $state(0);
	let sum = $derived(a + untrack(() => b));
	$effect(() => {
		console.log('effect ' + a + ' ' + untrack(() => b) + ' ' + sum);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>

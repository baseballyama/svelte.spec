<script>
	import { untrack } from 'svelte';
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log(a, untrack(() => b));
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>

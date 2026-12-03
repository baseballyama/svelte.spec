<script>
	import { untrack } from 'svelte';
	let a = $state(1);
	let trigger = $state(0);
	const doubled = $derived(a * 2);
	$effect(() => {
		trigger;
		console.log('effect ' + untrack(() => doubled));
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => trigger++}>trigger</button>

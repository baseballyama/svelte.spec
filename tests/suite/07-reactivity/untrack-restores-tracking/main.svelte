<script>
	import { untrack } from 'svelte';
	let a = $state(0);
	let b = $state(0);
	let c = $state(0);
	$effect(() => {
		untrack(() => {
			untrack(() => a);
			b;
		});
		console.log('effect ' + c);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<button onclick={() => c++}>c</button>

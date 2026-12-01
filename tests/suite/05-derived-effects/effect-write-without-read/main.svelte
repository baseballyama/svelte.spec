<script>
	import { untrack } from 'svelte';
	let source = $state(0);
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('effect', source);
		a = source + 1;
		b = untrack(() => b) + 1;
	});
</script>

<button onclick={() => source++}>inc</button>
<output>{a} {b}</output>

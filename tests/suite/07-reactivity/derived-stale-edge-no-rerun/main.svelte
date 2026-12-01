<script>
	import { untrack } from 'svelte';
	let useA = $state(true);
	let a = $state(1);
	let b = $state(1);
	let n = $state(0);
	const d = $derived(useA ? { v: a } : { v: b });
	$effect(() => {
		useA;
		untrack(() => n++);
	});
	$effect(() => {
		console.log('effect ' + d.v);
	});
</script>

<button onclick={() => (useA = false)}>useA</button>
<button onclick={() => (a = 2)}>a</button>

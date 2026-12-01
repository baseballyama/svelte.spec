<script>
	import { untrack } from 'svelte';
	let s0 = $state(3);
	let s1 = $state(3);
	$effect(() => {
		const v = s0;
		console.log('run ' + s1);
		if (s1 < v) s1 = v;
		return () => {
			s1 = untrack(() => s1);
		};
	});
</script>

<button onclick={() => (s1 = 1)}>set</button>
<p>{s1}</p>

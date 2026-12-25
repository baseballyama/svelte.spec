<script>
	import Child from './Child.svelte';

	let s0 = $state(0);
	let s1 = $state();
</script>

<Child a={s0} b={s0} bind:c={s1} />
<output>{s0} {s1}</output>

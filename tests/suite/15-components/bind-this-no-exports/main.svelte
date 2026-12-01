<script>
	import Plain from './Plain.svelte';
	let a = $state();
	let b = $state();
</script>

<Plain bind:this={a} /><Plain bind:this={b} />
<span>{typeof a} {a === null} {a === b}</span>

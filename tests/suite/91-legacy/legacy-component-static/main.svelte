<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let Current = A;
</script>

<Current />
<button on:click={() => (Current = B)}>swap</button>
<p>{Current === B}</p>

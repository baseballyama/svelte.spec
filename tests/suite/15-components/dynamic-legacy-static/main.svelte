<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let Current = A;
	let count = 0;
</script>

<button on:click={() => { Current = B; count++; }}>swap {count}</button>
<Current />

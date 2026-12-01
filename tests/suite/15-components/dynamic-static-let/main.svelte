<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let Current = A;
	let count = $state(0);
</script>

<button onclick={() => { Current = B; count++; }}>swap {count}</button>
<Current />

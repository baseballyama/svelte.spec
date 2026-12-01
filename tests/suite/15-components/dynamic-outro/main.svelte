<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let Current = $state(A);
</script>

<button onclick={() => (Current = B)}>swap</button>
<Current />

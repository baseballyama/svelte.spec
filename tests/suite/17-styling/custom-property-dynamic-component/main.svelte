<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let D = $state(A);
</script>

<button onclick={() => (D = B)}>switch</button>
<D --color="red" />

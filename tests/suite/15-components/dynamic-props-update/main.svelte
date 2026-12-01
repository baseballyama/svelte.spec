<script>
	import A from './A.svelte';

	let Current = $state(A);
	let label = $state(1);
</script>

<button onclick={() => label++}>inc</button>
<Current {label} />

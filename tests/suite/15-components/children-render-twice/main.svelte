<script>
	import Twice from './Twice.svelte';
	let count = $state(0);
</script>

<button onclick={() => count++}>inc</button>
<Twice><span>{count}</span></Twice>

<script>
	import Child from './Child.svelte';

	let s = $state(1);
</script>

<Child b={s} change={() => (s = 0)} />

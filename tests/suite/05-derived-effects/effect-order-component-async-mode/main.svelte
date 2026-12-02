<script>
	import Child from './Child.svelte';
	let n = $state(0);
	$effect(() => {
		console.log('parent', n);
	});
</script>

<Child {n} />
<button onclick={() => n++}>inc</button>

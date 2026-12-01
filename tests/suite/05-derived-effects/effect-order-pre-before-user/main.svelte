<script>
	import Child from './Child.svelte';
	let n = $state(0);
	$effect(() => {
		console.log('parent effect ' + n);
	});
	$effect.pre(() => {
		console.log('parent pre ' + n);
	});
</script>

<button onclick={() => n++}>inc</button>
<Child {n} />

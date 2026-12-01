<script>
	import Child from './Child.svelte';
	$effect(() => console.log('parent top-level effect'));
	$effect.root(() => {
		$effect(() => console.log('effect in root'));
	});
	$effect.pre(() => {
		$effect(() => console.log('effect in pre'));
	});
</script>
<Child />

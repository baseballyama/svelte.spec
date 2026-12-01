<script>
	import Child from './Child.svelte';
	console.log('parent script');
	$effect.pre(() => console.log('parent pre'));
	$effect(() => console.log('parent effect'));
</script>

<span>before</span>
<Child name="a" />
<span>between</span>
<Child name="b" />
<span>after</span>

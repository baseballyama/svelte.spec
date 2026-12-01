<script>
	import Child from './Child.svelte';
	$effect.pre(() => console.log('pre'));
	$effect(() => console.log('effect'));
	const a = () => console.log('action');
</script>

<div use:a>
	<span {@attach () => console.log('attachment')}></span>
	<Child />
</div>

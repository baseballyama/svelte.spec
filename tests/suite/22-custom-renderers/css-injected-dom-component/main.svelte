<script>
	import Child from './Child.svelte';
	const before = document.head.querySelectorAll('style').length;
	$effect(() => { console.log(document.head.querySelectorAll('style').length - before); });
</script>
<Child />

<script>
	import C7 from './C7.svelte';
	console.log('init 1.0.0 0');
	$effect(() => {
		console.log('run 1.0.0 1');
	});
</script>

<i id="m1.0.0"></i>
<C7 />

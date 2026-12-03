<script>
	import C4 from './C4.svelte';
	$effect(() => {
		console.log('run 0.0.0.1 0');
		return () => console.log('teardown 0.0.0.1 0 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
<C4 />

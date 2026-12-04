<script>
	import C20 from './C20.svelte';
	$effect(() => {
		console.log('run 0.1.0.1 0');
		return () => console.log('teardown 0.1.0.1 0 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	console.log('init 0.1.0.1 1');
	$effect(() => {
		console.log('run 0.1.0.1 2');
		return () => console.log('teardown 0.1.0.1 2 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1"></i>
<C20 />

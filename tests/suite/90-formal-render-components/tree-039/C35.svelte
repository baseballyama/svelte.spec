<script>
	import C36 from './C36.svelte';
	$effect(() => {
		console.log('run 2.1.0.0 0');
		return () => console.log('teardown 2.1.0.0 0 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

<i id="m2.1.0.0"></i>
<C36 />

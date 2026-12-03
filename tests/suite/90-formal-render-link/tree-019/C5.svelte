<script>
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	$effect(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
<C6 />
<C7 />

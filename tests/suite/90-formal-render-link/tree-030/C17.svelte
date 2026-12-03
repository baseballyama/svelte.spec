<script>
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	$effect(() => {
		console.log('run 2.0.0.0 0');
		return () => console.log('teardown 2.0.0.0 0 ' + (document.getElementById('m2.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0"></i>
<C18 />
<C19 />

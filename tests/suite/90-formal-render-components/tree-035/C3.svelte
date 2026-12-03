<script>
	import { setContext } from 'svelte';
	setContext('a', 3);
	$effect(() => {
		console.log('run 0.0.0.0.0.0 1');
		return () => console.log('teardown 0.0.0.0.0.0 1 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>

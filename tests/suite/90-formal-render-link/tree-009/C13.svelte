<script>
	import { setContext } from 'svelte';
	setContext('a', 7);
	setContext('c', 8);
	$effect(() => {
		console.log('run 2.0.0.0.0 2');
		return () => console.log('teardown 2.0.0.0.0 2 ' + (document.getElementById('m2.0.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0.0"></i>

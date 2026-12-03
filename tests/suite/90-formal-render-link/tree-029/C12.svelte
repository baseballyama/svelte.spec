<script>
	import { setContext } from 'svelte';
	setContext('b', 6);
	$effect(() => {
		console.log('run 0.0.1.1.1 1');
		return () => console.log('teardown 0.0.1.1.1 1 ' + (document.getElementById('m0.0.1.1.1') !== null));
	});
</script>

<i id="m0.0.1.1.1"></i>

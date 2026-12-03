<script>
	import { setContext } from 'svelte';
	setContext('b', 2);
	$effect(() => {
		console.log('run 0.2.0.1.0.1 1');
		return () => console.log('teardown 0.2.0.1.0.1 1 ' + (document.getElementById('m0.2.0.1.0.1') !== null));
	});
</script>

<i id="m0.2.0.1.0.1"></i>

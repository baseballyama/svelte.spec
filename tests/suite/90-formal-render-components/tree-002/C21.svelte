<script>
	import { setContext } from 'svelte';
	setContext('a', 4);
	$effect(() => {
		console.log('run 1.1.0.1 1');
		return () => console.log('teardown 1.1.0.1 1 ' + (document.getElementById('m1.1.0.1') !== null));
	});
	console.log('init 1.1.0.1 2');
</script>

<i id="m1.1.0.1"></i>

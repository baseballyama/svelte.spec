<script>
	import { setContext } from 'svelte';
	setContext('c', 5);
	$effect.pre(() => {
		console.log('init 0.0.1.0.1 1');
	});
	$effect(() => {
		console.log('run 0.0.1.0.1 2');
		return () => console.log('teardown 0.0.1.0.1 2 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
</script>

<i id="m0.0.1.0.1"></i>

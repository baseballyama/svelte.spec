<script>
	import { setContext } from 'svelte';
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 1.1.0.0 1');
	});
	$effect(() => {
		console.log('run 1.1.0.0 2');
		return () => console.log('teardown 1.1.0.0 2 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.0"></i>

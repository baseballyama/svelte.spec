<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
	$effect(() => {
		console.log('run 1.0.0.0 1');
		return () => console.log('teardown 1.0.0.0 1 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	setContext('b', 8);
</script>

<i id="m1.0.0.0"></i>

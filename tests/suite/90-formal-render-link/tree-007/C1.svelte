<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	$effect(() => {
		console.log('run 0 1');
	});
	$effect.pre(() => {
		console.log('init 0 2');
	});
	setContext('c', 3);
</script>

<i id="m0"></i>

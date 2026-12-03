<script>
	import { setContext } from 'svelte';
	setContext('a', 9);
	$effect.pre(() => {
		console.log('init 1 1');
	});
	console.log('init 1 2');
	$effect(() => {
		console.log('run 1 3');
		return () => console.log('teardown 1 3 ' + (document.getElementById('m1') !== null));
	});
</script>

<i id="m1"></i>

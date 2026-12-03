<script>
	import { getContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.1.0 0');
	});
	console.log('init 1.1.0 1');
	console.log('got 1.1.0 2 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.1.0 3');
	});
	console.log('init 1.1.0 4');
</script>

<i id="m1.1.0"></i>

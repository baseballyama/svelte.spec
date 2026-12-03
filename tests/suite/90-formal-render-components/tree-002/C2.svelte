<script>
	import { setContext } from 'svelte';
	import C3 from './C3.svelte';
	setContext('a', 6);
	$effect.pre(() => {
		console.log('init 0.0.0 1');
	});
	setContext('a', 2);
	$effect(() => {
		console.log('run 0.0.0 3');
	});
	console.log('init 0.0.0 4');
</script>

<i id="m0.0.0"></i>
<C3 />

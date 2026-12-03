<script>
	import { setContext } from 'svelte';
	import C2 from './C2.svelte';
	setContext('b', 8);
	$effect(() => {
		console.log('run 0 1');
	});
	console.log('init 0 2');
	console.log('init 0 3');
</script>

<i id="m0"></i>
<C2 />

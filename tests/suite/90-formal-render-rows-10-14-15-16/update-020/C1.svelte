<script>
	import { onDestroy, onMount } from 'svelte';
	import C2 from './C2.svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	console.log('init 0.0 1');
	onMount(() => {
		console.log('run 0.0 2');
	});
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
<C2 />

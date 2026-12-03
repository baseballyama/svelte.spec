<script>
	import { getContext, onMount } from 'svelte';
	import C15 from './C15.svelte';
	console.log('init 0.1.1.1 0');
	onMount(() => {
		console.log('run 0.1.1.1 1');
	});
	console.log('got 0.1.1.1 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.1.1.1 3');
		return () => console.log('teardown 0.1.1.1 3 ' + (document.getElementById('m0.1.1.1') !== null));
	});
</script>

<i id="m0.1.1.1"></i>
<C15 />

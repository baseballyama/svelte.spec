<script>
	import { getContext, onMount } from 'svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run 0 0');
	});
	$effect(() => {
		console.log('run 0 1');
	});
	console.log('got 0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0 3');
	});
</script>

<i id="m0"></i>
<C2 />

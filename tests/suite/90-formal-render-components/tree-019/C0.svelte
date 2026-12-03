<script>
	import { getContext, onMount } from 'svelte';
	import C1 from './C1.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	$effect(() => {
		console.log('run r 1');
	});
	$effect(() => {
		console.log('run r 2');
	});
	console.log('got r 3 ' + String(getContext('a')));
</script>

<i id="mr"></i>
<C1 />

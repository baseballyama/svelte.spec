<script>
	import { getContext, onMount } from 'svelte';
	import C1 from './C1.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	console.log('got r 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init r 3');
	});
</script>

<i id="mr"></i>
<C1 />

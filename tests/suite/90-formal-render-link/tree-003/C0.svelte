<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C1 from './C1.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	setContext('a', 2);
	console.log('got r 3 ' + String(getContext('a')));
</script>

<i id="mr"></i>
<C1 />

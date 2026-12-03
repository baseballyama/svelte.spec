<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
	onMount(() => {
		console.log('run r 3');
		return () => console.log('teardown r 3 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
<C1 />
<C2 />
<C7 />

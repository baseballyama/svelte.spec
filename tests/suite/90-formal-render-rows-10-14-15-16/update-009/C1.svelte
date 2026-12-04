<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	console.log('got 0 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null)));
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
	console.log('init 0 3');
	onDestroy(() => console.log('teardown 0 4 ' + (document.getElementById('m0') !== null)));
</script>

<i id="m0"></i>
<C2 />
<C5 />

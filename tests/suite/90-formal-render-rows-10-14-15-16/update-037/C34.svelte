<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C35 from './C35.svelte';
	onMount(() => {
		console.log('run 1.2.1.2 0');
	});
	console.log('got 1.2.1.2 1 ' + String(getContext('b')));
	console.log('init 1.2.1.2 2');
	onDestroy(() => console.log('teardown 1.2.1.2 3 ' + (document.getElementById('m1.2.1.2') !== null)));
</script>

<i id="m1.2.1.2"></i>
<C35 />

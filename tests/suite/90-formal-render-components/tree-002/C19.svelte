<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	onDestroy(() => console.log('teardown 1.1.0 0 ' + (document.getElementById('m1.1.0') !== null)));
	console.log('got 1.1.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.1.0 2');
	});
</script>

<i id="m1.1.0"></i>
<C20 />
<C21 />

<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	setContext('b', 5);
	onDestroy(() => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null)));
	onMount(() => {
		console.log('run 2.1 2');
	});
	console.log('got 2.1 3 ' + String(getContext('b')));
</script>

<i id="m2.1"></i>
<C24 />
<C25 />

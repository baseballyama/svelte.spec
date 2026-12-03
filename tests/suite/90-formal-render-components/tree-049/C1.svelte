<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	setContext('a', 5);
	onMount(() => {
		console.log('run 0 2');
	});
</script>

<i id="m0"></i>
<C2 />

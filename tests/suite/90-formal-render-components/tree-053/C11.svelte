<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C12 from './C12.svelte';
	console.log('got 0.1.1 0 ' + String(getContext('c')));
	setContext('b', 6);
	onMount(() => {
		console.log('run 0.1.1 2');
		return () => console.log('teardown 0.1.1 2 ' + (document.getElementById('m0.1.1') !== null));
	});
</script>

<i id="m0.1.1"></i>
<C12 />

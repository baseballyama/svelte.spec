<script>
	import { onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	setContext('a', 9);
	onMount(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />

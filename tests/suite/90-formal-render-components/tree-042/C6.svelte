<script>
	import { onMount, setContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 0.0.1 0');
		return () => console.log('teardown 0.0.1 0 ' + (document.getElementById('m0.0.1') !== null));
	});
	setContext('a', 7);
</script>

<i id="m0.0.1"></i>
<C7 />
<C8 />

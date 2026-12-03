<script>
	import { onMount, setContext } from 'svelte';
	import C11 from './C11.svelte';
	import C15 from './C15.svelte';
	onMount(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
	setContext('b', 3);
	setContext('b', 6);
	onMount(() => {
		console.log('run 0.1 3');
		return () => console.log('teardown 0.1 3 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
<C11 />
<C15 />

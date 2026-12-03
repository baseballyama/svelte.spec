<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	onDestroy(() => console.log('teardown 1.1.1 0 ' + (document.getElementById('m1.1.1') !== null)));
	onMount(() => {
		console.log('run 1.1.1 1');
		return () => console.log('teardown 1.1.1 1 ' + (document.getElementById('m1.1.1') !== null));
	});
	setContext('a', 4);
</script>

<i id="m1.1.1"></i>
<C8 />
<C9 />

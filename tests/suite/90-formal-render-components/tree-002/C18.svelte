<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C19 from './C19.svelte';
	$effect(() => {
		console.log('run 1.1 0');
	});
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.1 2 ' + (document.getElementById('m1.1') !== null)));
	setContext('a', 1);
	setContext('a', 4);
	onDestroy(() => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
<C19 />

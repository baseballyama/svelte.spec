<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C23 from './C23.svelte';
	onMount(() => {
		console.log('run 1.2 0');
	});
	onDestroy(() => console.log('teardown 1.2 1 ' + (document.getElementById('m1.2') !== null)));
	setContext('c', 5);
</script>

<i id="m1.2"></i>
<C23 />

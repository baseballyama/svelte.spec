<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import C1 from './C1.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	onMount(() => {
		console.log('run r 1');
	});
	console.log('had r 2 ' + hasContext('c'));
	setContext('b', 4);
</script>

<i id="mr"></i>
<C1 />

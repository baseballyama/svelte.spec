<script>
	import { onMount, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	setContext('a', 7);
	console.log('init r 2');
</script>

<i id="mr"></i>
<C1 />
<C6 />

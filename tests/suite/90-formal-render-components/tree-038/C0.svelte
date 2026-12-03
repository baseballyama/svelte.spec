<script>
	import { getContext, onMount } from 'svelte';
	import C1 from './C1.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
<C1 />

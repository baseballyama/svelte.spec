<script>
	import { getContext, onMount } from 'svelte';
	import C1 from './C1.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('got r 1 ' + String(getContext('b')));
	console.log('got r 2 ' + String(getContext('a')));
</script>

<i id="mr"></i>
<C1 />

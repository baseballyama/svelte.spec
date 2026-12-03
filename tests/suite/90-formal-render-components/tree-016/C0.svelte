<script>
	import { getContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	setContext('c', 2);
	setContext('b', 1);
</script>

<i id="mr"></i>
<C1 />

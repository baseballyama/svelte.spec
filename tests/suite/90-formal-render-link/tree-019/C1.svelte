<script>
	import { getContext, setContext } from 'svelte';
	import C2 from './C2.svelte';
	console.log('got 0.0 0 ' + String(getContext('a')));
	setContext('b', 9);
	setContext('b', 3);
</script>

<i id="m0.0"></i>
<C2 />

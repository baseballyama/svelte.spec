<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import C6 from './C6.svelte';
	console.log('got 1 0 ' + String(getContext('b')));
	console.log('had 1 1 ' + hasContext('a'));
	setContext('c', 3);
</script>

<i id="m1"></i>
<C6 />

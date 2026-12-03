<script>
	import { getContext, hasContext } from 'svelte';
	import C13 from './C13.svelte';
	console.log('got 0.1 0 ' + String(getContext('c')));
	console.log('had 0.1 1 ' + hasContext('a'));
</script>

<i id="m0.1"></i>
<C13 />

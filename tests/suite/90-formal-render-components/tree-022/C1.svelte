<script>
	import { setContext } from 'svelte';
	import C2 from './C2.svelte';
	setContext('a', 7);
	setContext('b', 9);
</script>

<i id="m0"></i>
<C2 />

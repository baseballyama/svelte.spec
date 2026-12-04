<script>
	import { setContext } from 'svelte';
	import C1 from './C1.svelte';
	setContext('c', 2);
</script>

<i id="mr"></i>
<C1 />

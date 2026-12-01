<script>
	import { setContext } from 'svelte';
	import Override from './Override.svelte';
	import Show from './Show.svelte';
	setContext('k', 'outer');
</script>

<Override />
<Show />

<script>
	import { onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C16 from './C16.svelte';
	import C31 from './C31.svelte';
	onMount(() => {
		console.log('run r 0');
	});
</script>

<i id="mr"></i>
<C1 />
<C16 />
<C31 />

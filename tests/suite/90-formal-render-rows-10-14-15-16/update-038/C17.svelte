<script>
	import { onMount, setContext } from 'svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	setContext('c', 2);
	onMount(() => {
		console.log('run 0.2.1 1');
	});
</script>

<i id="m0.2.1"></i>
<C18 />
<C19 />

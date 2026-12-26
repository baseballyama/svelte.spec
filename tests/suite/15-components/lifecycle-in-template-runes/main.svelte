<script>
	import { onMount, onDestroy } from 'svelte';
	let { n = 0 } = $props();
	function register() {
		onMount(() => {
			console.log('mount');
			return () => console.log('cleanup');
		});
		onDestroy(() => console.log('destroy'));
		return n;
	}
</script>

<p>{register()}</p>

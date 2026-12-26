<script>
	import { onMount, onDestroy } from 'svelte';
	export let n = 0;
	onMount(() => console.log('script'));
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

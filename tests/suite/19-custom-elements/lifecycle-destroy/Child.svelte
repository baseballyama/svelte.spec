<svelte:options customElement="ce-t-destroy" />

<script>
	import { onDestroy } from 'svelte';

	$effect(() => () => console.log('teardown'));
	onDestroy(() => console.log('destroy'));
</script>

<p>content</p>

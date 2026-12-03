<script>
	import Widget from './Widget.svelte';
	let { a } = $props();
</script>

<!-- svelte-ignore a11y_missing_attribute -->
{#if a}<img src="a" />{/if}
<!-- svelte-ignore a11y_missing_attribute -->
<Widget><img src="b" /></Widget>
<img src="c" />

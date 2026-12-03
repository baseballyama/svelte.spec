<script>
	import Child from './Child.svelte';
	let { n = 1 } = $props();
</script>

<Child>
	{@const foo = n * 2}
	{foo}
	{#snippet prop()}{foo}{/snippet}
</Child>

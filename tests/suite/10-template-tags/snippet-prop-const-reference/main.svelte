<script>
	import Child from './Child.svelte';
	let n = $state(1);
</script>

<Child>
	{@const foo = n * 2}
	{foo}
	{#snippet prop()}{foo}{/snippet}
</Child>

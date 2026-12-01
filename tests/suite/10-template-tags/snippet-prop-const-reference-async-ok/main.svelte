<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const foo = 'bar'}
	{foo}
	<Child>
		{#snippet prop()}{foo}{/snippet}
	</Child>
	{#snippet prop()}
		{@const foo = 'baz'}
		{foo}
	{/snippet}
</Child>

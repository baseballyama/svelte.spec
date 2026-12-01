<script>
	import Child from './Child.svelte';
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<Child>
	{@const foo = n * 2}
	<Child>
		{#snippet prop()}{foo}{/snippet}
	</Child>
	{#snippet prop()}
		{@const foo = n * 3}
		{foo}
	{/snippet}
</Child>

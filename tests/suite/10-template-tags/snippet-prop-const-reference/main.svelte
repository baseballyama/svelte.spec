<script>
	import Child from './Child.svelte';
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<svelte:boundary onerror={(e) => console.log(e.name)}>
	<Child>
		{@const foo = n * 2}
		{foo}
		{#snippet prop()}{foo}{/snippet}
	</Child>
</svelte:boundary>

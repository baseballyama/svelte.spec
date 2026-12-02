<script>
	import Child from './Child.svelte';
	let obj = { x: 'a' };
	let list = [{}];
</script>

<Child bind:value={obj.x} />
{#each list as item}
	<Child bind:value={item.v} />
{/each}
<p>{obj.x} {list[0].v}</p>

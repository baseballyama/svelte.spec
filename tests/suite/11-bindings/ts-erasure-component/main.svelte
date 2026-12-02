<script lang="ts">
	import Child from './Child.svelte';
	let obj: { a: string } = $state({ a: 'x' });
</script>

<Child bind:value={obj.a as string} />
<Child bind:value={obj!.a} />
<output>{obj.a}</output>

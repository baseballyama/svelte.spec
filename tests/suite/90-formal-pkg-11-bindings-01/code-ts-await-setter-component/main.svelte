<script lang="ts">
	import Child from './Child.svelte';
	let value: any = $state('v');
	let obj: any = $state({ a: 'a' });
	const fixed = 'f';
</script>

<Child bind:value={() => value, (async (v) => { value = await v; }) as any} />

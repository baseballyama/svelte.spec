<script lang="ts">
	import Child from './Child.svelte';
	let value: any = $state('v');
	let obj: any = $state({ a: 'a' });
	const fixed = 'f';
</script>

{#snippet s(p)}<input type="radio" value="a" bind:group={(p as any).x} />{/snippet}

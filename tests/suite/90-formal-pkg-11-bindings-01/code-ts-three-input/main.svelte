<script lang="ts">
	import Child from './Child.svelte';
	let value: any = $state('v');
	let obj: any = $state({ a: 'a' });
	const fixed = 'f';
</script>

<input bind:value={(() => value)!, ((v) => (value = v))!, 1 as any} />

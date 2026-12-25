<script lang="ts">
	import Child from './Child.svelte';
	let value: any = $state('v');
	let obj: any = $state({ a: 'a' });
	const fixed = 'f';
</script>

<input type="radio" value="a" bind:group={(() => value)!, (() => {})!} />

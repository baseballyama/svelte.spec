<script>
	import Child from './Child.svelte';
	import Text from './Text.svelte';

	let n = $state(0);
	let m = $state(0);
</script>

<Text {m} />
{#if true}<Child {n} {m} set={(v) => (m = v)} />{/if}
<button onclick={() => n++}>x</button>

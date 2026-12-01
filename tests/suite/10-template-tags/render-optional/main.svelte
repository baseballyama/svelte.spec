<script>
	import Child from './Child.svelte';
	let s = $state(null);
</script>

{#snippet x()}<b>x</b>{/snippet}

<button onclick={() => (s = s ? null : x)}>toggle</button>
<Child children={s} />
<p>{@render s?.()}</p>

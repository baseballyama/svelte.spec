<script module>
	const s = 'module';
	const read = () => typeof s;
</script>

<script>
	let n = $state(1);
	const set = () => (n = 2);
	const r = () => typeof s;
</script>

{#snippet s()}<button onclick={set}>{n}</button>{/snippet}

<i>{read()}</i><i>{r()}</i>{@render s()}{#if true}<i>{((v) => typeof v)(s)}</i>{/if}

<script module>
	const b = () => 'module';
	const m = () => b.call();
</script>

<script>
	let b = $state(() => 'instance');
	const set = () => (b = null);
	const i = () => b.call();
</script>

<i>{m()}</i><i>{i()}</i><i>{b.call()}</i>{#if true}<i>{b.call()}</i>{/if}{#each [1] as n}<i>{n}{b.call()}</i>{/each}

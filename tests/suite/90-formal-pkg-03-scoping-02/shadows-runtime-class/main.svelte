<script module>
	const b = () => 'module';
	const m = () => b.call();
</script>

<script>
	class b {
		static call() {
			return 'instance';
		}
	}
	const i = () => b.call();
</script>

<i>{m()}</i><i>{i()}</i><i>{b.call()}</i>{#if true}<i>{b.call()}</i>{/if}{#each [1] as n}<i>{n}{b.call()}</i>{/each}

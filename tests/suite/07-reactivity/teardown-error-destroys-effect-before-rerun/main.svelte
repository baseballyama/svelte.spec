<script>
	let s = $state(0);
	let own = true;
	let nested = true;
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => {
			console.log('own ' + s);
			return () => {
				if (own) {
					own = false;
					throw new Error('own teardown');
				}
			};
		});
		return '';
	})()}
</svelte:boundary>
<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => {
			console.log('parent ' + s);
			$effect(() => () => {
				if (nested) {
					nested = false;
					throw new Error('child teardown');
				}
			});
		});
		return '';
	})()}
</svelte:boundary>
<button onclick={() => s++}>inc</button>

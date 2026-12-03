<script>
	const s = $state({ c: 0, x: 0 });
</script>

<button onclick={() => s.c++}>inc</button>
<svelte:boundary onerror={(e) => console.log('handled ' + e.message)}>
	{(() => {
		$effect.root(() => {
			$effect(() => {
				const c = s.c;
				if (c === 0) return;
				const x = s.x;
				console.log('run ' + c + ' ' + x);
				if (x === 0) {
					s.x = 1;
					throw new Error('boom');
				}
			});
		});
		return '';
	})()}
</svelte:boundary>
<output>{s.x}</output>

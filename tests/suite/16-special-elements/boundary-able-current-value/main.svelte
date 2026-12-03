<script>
	let a_handles = $state(true);
	let b_handles = $state(false);
	let a = $state(0);
	let b = $state(0);
	function check(v) {
		if (v > 0) throw new Error('x');
		return v;
	}
</script>

{#snippet b_failed()}<p>B inner failed</p>{/snippet}

<svelte:boundary onerror={() => console.log('A outer onerror')}>
	<svelte:boundary onerror={a_handles ? () => console.log('A inner onerror') : null}>
		<p>A {check(a)}</p>
	</svelte:boundary>
	{#snippet failed()}<p>A outer failed</p>{/snippet}
</svelte:boundary>

<svelte:boundary onerror={() => console.log('B outer onerror')}>
	<svelte:boundary failed={b_handles ? b_failed : null}>
		<p>B {check(b)}</p>
	</svelte:boundary>
	{#snippet failed()}<p>B outer failed</p>{/snippet}
</svelte:boundary>

<button onclick={() => (a_handles = false)}>A off</button>
<button onclick={() => a++}>A fail</button>
<button onclick={() => (b_handles = true)}>B on</button>
<button onclick={() => b++}>B fail</button>

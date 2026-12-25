<script>
	/** @param {string} label */
	const fn = (label) => (/** @type {Element} */ el, /** @type {any} */ p, /** @type {any} */ o) => {
		console.log(`${el.id.slice(1)}: ${label}(el,${p},${o})`);
		return {};
	};
	/** @param {number} i */
	const ev = (i) => {
		console.log(`${i}: ev ${i}`);
		return i;
	};
	const f = fn('f');
	const n = undefined;
	const z = null;
	const t = { f: fn('t.f'), 'my-fn': fn('t.my-fn'), '1x': fn('t.1x'), 'é': fn('t.é'), 'b?c': fn('t.b?c'), $x_1: fn('t.$x_1'), class: fn('t.class'), a: { b: fn('t.a.b'), 'c-d': { e: fn('t.a.c-d.e') } } };

	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>change</button>

<svelte:boundary onerror={() => console.log('0: error')}>
	{#if show}<p id="e0" in:n?.f={ev(0)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('1: error')}>
	{#if show}<p id="e1" in:n?.f.g = "{ev(1)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('2: error')}>
	{#if show}<p id="e2" in:n?.my-fn={ev(2)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('3: error')}>
	{#if show}<p id="e3" in:z?.f={ev(3)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('4: error')}>
	{#if show}<p id="e4" in:t.q = "{ev(4)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('5: error')}>
	{#if show}<p id="e5" in:t.my-q={ev(5)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('6: error')}>
	{#if show}<p id="e6" in:t.q?.f={ev(6)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('7: error')}>
	{#if show}<p id="e7" in:t.a = "{ev(7)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('8: error')}>
	{#if show}<p id="e8" in:t.a.={ev(8)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('9: error')}>
	{#if show}<p id="e9" in:n>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>

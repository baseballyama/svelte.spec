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
	{#if show}<p id="e0" in:f={ev(0)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('1: error')}>
	{#if show}<p id="e1" in:t.f = "{ev(1)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('2: error')}>
	{#if show}<p id="e2" in:t?.f={ev(2)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('3: error')}>
	{#if show}<p id="e3" in:t.a.b={ev(3)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('4: error')}>
	{#if show}<p id="e4" in:t.a?.b = "{ev(4)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('5: error')}>
	{#if show}<p id="e5" in:t?.a?.b={ev(5)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('6: error')}>
	{#if show}<p id="e6" in:t.my-fn={ev(6)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('7: error')}>
	{#if show}<p id="e7" in:t?.my-fn = "{ev(7)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('8: error')}>
	{#if show}<p id="e8" in:t.a.c-d.e={ev(8)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('9: error')}>
	{#if show}<p id="e9" in:t.a?.c-d?.e={ev(9)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('10: error')}>
	{#if show}<p id="e10" in:t.1x = "{ev(10)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('11: error')}>
	{#if show}<p id="e11" in:t.é={ev(11)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('12: error')}>
	{#if show}<p id="e12" in:t?.é={ev(12)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('13: error')}>
	{#if show}<p id="e13" in:t.b?c = "{ev(13)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('14: error')}>
	{#if show}<p id="e14" in:t.$x_1={ev(14)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('15: error')}>
	{#if show}<p id="e15" in:t.class={ev(15)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('16: error')}>
	{#if show}<p id="e16" in:t.f..g = "{ev(16)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('17: error')}>
	{#if show}<p id="e17" in:t.f.={ev(17)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('18: error')}>
	{#if show}<p id="e18" in:t.a.b?.={ev(18)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('19: error')}>
	{#if show}<p id="e19" in:t.a.b?..c>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
